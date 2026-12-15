-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.resumeDispatchCode_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T20:37:19.658313+00:00
-- url     : https://prove2.me/submissions/c2fe43f3-d2e4-4eb3-87d7-2555a3bd9e34

import Definitions.hex_d5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerControl

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem resumeDispatch_fetch (leading : List ArithmeticInstruction)
    (target : ℕ) (rest : List ℕ) :
    let p := leading ++ resumeDispatchCode leading.length (target :: rest)
    p[leading.length]? = some (.natConst 55 target) ∧
      p[leading.length + 1]? = some (.natBranch 54 55 (leading.length + 2) (leading.length + 3)) ∧
      p[leading.length + 2]? = some (.natBranch 55 54 target (leading.length + 3)) := by
  dsimp only
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [resumeDispatchCode]

private theorem resumeDispatch_skip {p : List ArithmeticInstruction} {s : ArithmeticState}
    {pc target : ℕ} (hp : s.pc = pc) (hh : s.halted = false)
    (hSaved : target < s.nr 54)
    (h0 : p[pc]? = some (.natConst 55 target))
    (h1 : p[pc + 1]? = some (.natBranch 54 55 (pc + 2) (pc + 3))) :
    (arithmeticStep p)^[2] s =
      {s with pc := pc + 3, nr := Function.update s.nr 55 target} := by
  simp [Function.iterate_succ_apply', arithmeticStep, hp, hh, h0, h1, not_le.mpr hSaved]

private theorem resumeDispatch_hit {p : List ArithmeticInstruction} {s : ArithmeticState}
    {pc target : ℕ} (hp : s.pc = pc) (hh : s.halted = false)
    (hSaved : s.nr 54 = target)
    (h0 : p[pc]? = some (.natConst 55 target))
    (h1 : p[pc + 1]? = some (.natBranch 54 55 (pc + 2) (pc + 3)))
    (h2 : p[pc + 2]? = some (.natBranch 55 54 target (pc + 3))) :
    (arithmeticStep p)^[3] s =
      {s with pc := target, nr := Function.update s.nr 55 target} := by
  simp [Function.iterate_succ_apply', arithmeticStep, hp, hh, h0, h1, h2, hSaved]

/-- When the saved continuation is in the table and all earlier entries
are smaller, each rejected entry costs two steps and the match costs three.
Runtime is bounded by the fixed program's dispatch table length. -/
theorem resumeDispatchCode_correct (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target) :
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r := by
  induction before generalizing leading s with
  | nil =>
    obtain ⟨h0, h1, h2⟩ := resumeDispatch_fetch leading target after
    have he := resumeDispatch_hit hp hh hSaved h0 h1 h2
    dsimp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    rw [he]
    exact ⟨rfl, hh, rfl, rfl, rfl, fun r hr => Function.update_of_ne hr _ _⟩
  | cons head before ih =>
    let pc := leading.length
    let next := leading ++ [.natConst 55 head,
      .natBranch 54 55 (pc + 2) (pc + 3), .natBranch 55 54 head (pc + 3)]
    let p := leading ++ resumeDispatchCode pc (head :: (before ++ target :: after))
    let s' := {s with pc := pc + 3, nr := Function.update s.nr 55 head}
    obtain ⟨h0, h1, _⟩ := resumeDispatch_fetch leading head (before ++ target :: after)
    have hSmall : head < s.nr 54 := by rw [hSaved]; exact hBefore head (by simp)
    have hSkip : (arithmeticStep p)^[2] s = s' := resumeDispatch_skip hp hh hSmall h0 h1
    have hNext : next.length = pc + 3 := by simp [next, pc]
    have hSame : next ++ resumeDispatchCode next.length (before ++ target :: after) = p := by
      rw [hNext]
      simp [next, p, resumeDispatchCode, List.append_assoc]
    have hRun := ih next s' hNext.symm hh
      (by simp [s', hSaved]) (fun t ht => hBefore t (List.mem_cons_of_mem head ht))
    dsimp only at hRun
    rw [hSame] at hRun
    have hTime : 2 * (head :: before).length + 3 = (2 * before.length + 3) + 2 := by
      simp only [List.length_cons]
      omega
    change let u := (arithmeticStep p)^[2 * (head :: before).length + 3] s;
      u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
        u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r
    dsimp only
    rw [hTime, Function.iterate_add_apply, hSkip]
    obtain ⟨hPc, hLive, hNat, hReal, hRR, hReg⟩ := hRun
    refine ⟨hPc, hLive, hNat, hReal, hRR, fun r hr => (hReg r hr).trans ?_⟩
    exact Function.update_of_ne hr _ _

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.Reduction

theorem solution (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target) :
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r := resumeDispatchCode_correct leading before after target s hp hh hSaved hBefore
#print axioms solution
