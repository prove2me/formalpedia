-- Prove2me | solution 1 for OnlineSteinitz.Reduction.adaptive_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:37:37.48547+00:00
-- url     : https://prove2.me/submissions/66ff6077-81c4-439a-8e85-34cf157dc036

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators

namespace OnlineSteinitz.Reduction.CausalAux
open OnlineSteinitz.Reduction

theorem adaptive_foldl {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (adversary : ℕ → List (ℕ × E) → E) (l : List ℕ) :
    ∀ r : Run T E, ∃ ys : List E, ys.length = l.length ∧
      (∀ i (h1 : i < ys.length) (h2 : i < l.length), ∃ h, ys[i] = adversary l[i] h) ∧
      l.foldl (fun r t => place rules ω r (adversary t r.placed)) r =
        ys.foldl (place rules ω) r := by
  induction l with
  | nil => intro r; exact ⟨[], rfl, fun i h1 => by simp at h1, rfl⟩
  | cons t l ih =>
    intro r
    obtain ⟨ys, hlen, hidx, hfold⟩ := ih (place rules ω r (adversary t r.placed))
    refine ⟨adversary t r.placed :: ys, by simp [hlen], ?_, ?_⟩
    · intro i h1 h2
      cases i with
      | zero => exact ⟨r.placed, rfl⟩
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact hidx i (by simp at h1; omega) (by simp at h2; omega)
    · simp only [List.foldl_cons]
      exact hfold

end OnlineSteinitz.Reduction.CausalAux

open OnlineSteinitz.Reduction OnlineSteinitz.Reduction.CausalAux

theorem solution {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (adversary : ℕ → List (ℕ × E) → E) :
    ∃ v : Fin T → E, (∀ i : Fin T, ∃ h : List (ℕ × E), v i = adversary i.val h) ∧
      adaptiveExecute rules ω adversary = execute rules ω (List.ofFn v) := by
  obtain ⟨ys, hlen, hidx, hfold⟩ := adaptive_foldl rules ω adversary (List.range T) (emptyRun T E)
  simp only [List.length_range] at hlen
  refine ⟨fun i => ys[i.val]'(by omega), ?_, ?_⟩
  · intro i
    obtain ⟨h, hh⟩ := hidx i.val (by omega) (by simp)
    exact ⟨h, by simpa using hh⟩
  · unfold adaptiveExecute execute
    rw [hfold]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2
      simp
