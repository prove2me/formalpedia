-- Prove2me | solution 1 for FrieszDUE.PIE.failure_set_pos_measure_46
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:41.895549+00:00
-- url     : https://prove2.me/submissions/1b68cde2-1738-40db-b60b-5c75cd1e0c13

import Mathlib
import Definitions.hex_6c.hex_be.Def_FrieszDUE_PIE_Setting

open MeasureTheory FrieszDUE.PIE

theorem solution {P W : Type*} [Fintype P] [DecidableEq W]
    (T : ℝ) (hT : 0 < T) (od : P → W) (Q : W → ℝ) (C : P → ℝ → (P → ℝ → ℝ) → ℝ)
    (hs : P → ℝ → ℝ) (hhs : hs ∈ Lambda T od Q)
    (hC_L2 : ∀ p, MemLp (fun t => C p t hs) 2 (ν T)) (p : P)
    (hSp : 0 < ν T {t | 0 < hs p t ∧ muOD T od C hs (od p) < C p t hs}) :
    ∃ ε > 0, ∃ δ > 0, 0 < ν T {t | 0 < hs p t ∧ muOD T od C hs (od p) + 2 * ε < C p t hs ∧
      δ < hs p t} := by
  let m := muOD T od C hs (od p)
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let A (n : ℕ) := {t | 0 < hs p t ∧ m + 2 * r n < C p t hs ∧ r n < hs p t}
  have cover : {t | 0 < hs p t ∧ m < C p t hs} ⊆ ⋃ n, A n := by
    rintro t ⟨hf, hc⟩
    have hmin : 0 < min (hs p t) ((C p t hs - m) / 2) :=
      lt_min hf (half_pos (sub_pos.mpr hc))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hmin
    obtain ⟨hflow, hgap⟩ := lt_min_iff.mp hn
    refine Set.mem_iUnion.mpr ⟨n, hf, ?_, hflow⟩
    change r n < (C p t hs - m) / 2 at hgap
    linarith only [hgap]
  have hne : ν T (⋃ n, A n) ≠ 0 := (hSp.trans_le (measure_mono cover)).ne'
  rw [Ne, measure_iUnion_null_iff] at hne
  obtain ⟨n, hn⟩ := not_forall.mp hne
  have hr : 0 < r n := by unfold r; positivity
  exact ⟨r n, hr, r n, hr, pos_of_ne_zero hn⟩
