-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.forestLeafTablesCode_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:20:47.437263+00:00
-- url     : https://prove2.me/submissions/f32ec089-41c0-4c79-8806-0e4889192e4a

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

theorem forestLeafTables_loop (s : ArithmeticState) (len width leaf dense start rem : ℕ)
    (hc : start + rem = len) (hlen : len ≤ width) (hsep : leaf + 2 * width ≤ dense)
    (hp : s.pc = 1) (hh : s.halted = false)
    (h133 : s.nr 133 = 1) (h112 : s.nr 112 = len) (h113 : s.nr 113 = width)
    (h117 : s.nr 117 = leaf) (h121 : s.nr 121 = dense) (h150 : s.nr 150 = start) :
    let t := (arithmeticStep forestLeafTablesCode)^[8 * rem + 1] s
    t.pc = 9 ∧ t.halted = false ∧ t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ r, r ≠ 150 → r ≠ 154 → r ≠ 155 → t.nr r = s.nr r) ∧
      (∀ j, start ≤ j → j < len →
        t.nm (leaf + (width + j)) = j ∧ t.nm (dense + j) = width + j) ∧
      ∀ x, (x < leaf + (width + start) ∨ leaf + (width + len) ≤ x) →
        (x < dense + start ∨ dense + len ≤ x) → t.nm x = s.nm x := by
  induction rem generalizing s start with
  | zero =>
    have eq : start = len := by omega
    simp [Function.iterate_one, arithmeticStep, forestLeafTablesCode, hp, hh, h112, h150, eq]
    exact fun j hj1 hj2 => by omega
  | succ rem ih =>
    have hlt : start < len := by omega
    let nm1 := Function.update (Function.update s.nm (leaf + (width + start)) start)
      (dense + start) (width + start)
    let nr1 := Function.update (Function.update (Function.update s.nr 154 (width + start))
      155 (dense + start)) 150 (start + 1)
    let t := {s with pc := 1, nr := nr1, nm := nm1}
    have step8 : (arithmeticStep forestLeafTablesCode)^[8] s = t := by
      simp [Function.iterate_succ_apply', arithmeticStep, forestLeafTablesCode, hp, hh, h112,
        h150, hlt.not_ge, h113, h117, h121, h133, t, nr1, nm1]
    have reg (r : ℕ) (a : r ≠ 150) (b : r ≠ 154) (c : r ≠ 155) : t.nr r = s.nr r := by
      simp [t, nr1, a, b, c]
    obtain ⟨hpc, hhr, hrr, hrm, hregs, hvals, hframe⟩ := ih t (start + 1) (by omega) rfl hh
      ((reg _ (by decide) (by decide) (by decide)).trans h133)
      ((reg _ (by decide) (by decide) (by decide)).trans h112)
      ((reg _ (by decide) (by decide) (by decide)).trans h113)
      ((reg _ (by decide) (by decide) (by decide)).trans h117)
      ((reg _ (by decide) (by decide) (by decide)).trans h121)
      (by simp [t, nr1])
    dsimp only
    rw [show 8 * (rem + 1) + 1 = (8 * rem + 1) + 8 by omega, Function.iterate_add_apply, step8]
    refine ⟨hpc, hhr, hrr, hrm,
      fun r hr0 hr4 hr5 => (hregs r hr0 hr4 hr5).trans (reg r hr0 hr4 hr5), ?_, ?_⟩
    · intro j hj1 hj2
      rcases eq_or_lt_of_le hj1 with rfl | hj'
      · have he1 := hframe (leaf + (width + start)) (Or.inl (by omega)) (Or.inl (by omega))
        have he2 := hframe (dense + start) (Or.inr (by omega)) (Or.inl (by omega))
        refine ⟨?_, ?_⟩
        · rw [he1]; simp [t, nm1, Function.update_of_ne (by omega : leaf + (width + start) ≠ dense + start)]
        · rw [he2]; simp [t, nm1]
      · exact hvals j hj' hj2
    · intro x hx1 hx2
      have hrec := hframe x (by rcases hx1 with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
        (by rcases hx2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
      rw [hrec]
      simp [t, nm1,
        Function.update_of_ne (by rcases hx2 with h | h <;> omega : x ≠ dense + start),
        Function.update_of_ne (by rcases hx1 with h | h <;> omega : x ≠ leaf + (width + start))]

theorem _root_.solution (s : ArithmeticState) (len width leaf dense : ℕ)
    (hlen : len ≤ width) (hsep : leaf + 2 * width ≤ dense)
    (hp : s.pc = 0) (hh : s.halted = false)
    (h133 : s.nr 133 = 1) (h112 : s.nr 112 = len) (h113 : s.nr 113 = width)
    (h117 : s.nr 117 = leaf) (h121 : s.nr 121 = dense) :
    let t := (arithmeticStep forestLeafTablesCode)^[8 * len + 2] s
    t.pc = 9 ∧ t.halted = false ∧ t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ r, r ≠ 150 → r ≠ 154 → r ≠ 155 → t.nr r = s.nr r) ∧
      (∀ j < len, t.nm (leaf + (width + j)) = j ∧ t.nm (dense + j) = width + j) ∧
      ∀ x, (x < leaf + width ∨ leaf + width + len ≤ x) →
        (x < dense ∨ dense + len ≤ x) → t.nm x = s.nm x := by
  let a := {s with pc := 1, nr := Function.update s.nr 150 0}
  have first : arithmeticStep forestLeafTablesCode s = a := by
    simp [arithmeticStep, forestLeafTablesCode, hp, hh, a]
  have reg (r : ℕ) (hne : r ≠ 150) : a.nr r = s.nr r := by simp [a, hne]
  have loop := forestLeafTables_loop a len width leaf dense 0 len (by omega) hlen hsep rfl hh
    ((reg _ (by decide)).trans h133) ((reg _ (by decide)).trans h112)
    ((reg _ (by decide)).trans h113) ((reg _ (by decide)).trans h117)
    ((reg _ (by decide)).trans h121) (by simp [a])
  dsimp only
  rw [show 8 * len + 2 = (8 * len + 1) + 1 by omega, Function.iterate_add_apply,
    Function.iterate_one, first]
  refine ⟨loop.1, loop.2.1, loop.2.2.1, loop.2.2.2.1,
    fun r hr0 hr4 hr5 => (loop.2.2.2.2.1 r hr0 hr4 hr5).trans (reg r hr0),
    fun j hj => loop.2.2.2.2.2.1 j (Nat.zero_le _) hj,
    fun x hx1 hx2 => loop.2.2.2.2.2.2 x (by simpa [Nat.add_assoc] using hx1)
      (by simpa [Nat.add_assoc] using hx2)⟩

end AdaptiveRefresh.Main.RAMImplementation


