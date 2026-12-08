-- Prove2me | solution 1 for OptDQI.lemma_D_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T13:55:35.046391+00:00
-- url     : https://prove2.me/submissions/1ba6feac-18c2-4904-9217-97affbd38981

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

/-! OptDQI Lemma D.3: cycles of one iteration of the optimized synchronized PEEA.
The helper lemmas `d4_deg_le`, `d4_quot_ne`, `d4_natDeg` are reused from our accepted proof of
OptDQI.lemma_D_4 (Prove2Me, 2026-12-08), Apache 2.0. -/

namespace OptDQI
open Polynomial

variable {F : Type*} [Field F]

lemma d4_deg_le (A B : F[X]) (hAB : degZ B < degZ A) (k : ℕ)
    (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) (j : ℕ) (hj : j < k) :
    (peeaSeq A B (j + 1)).degree ≤ (peeaSeq A B j).degree := by
  cases j with
  | zero =>
    show B.degree ≤ A.degree
    by_cases hB : B = 0
    · simp [hB]
    have hA : A ≠ 0 := by
      intro hA; unfold degZ at hAB; rw [if_pos hA, if_neg hB] at hAB; omega
    unfold degZ at hAB; rw [if_neg hA, if_neg hB] at hAB
    rw [degree_eq_natDegree hA, degree_eq_natDegree hB]
    exact_mod_cast (by omega : B.natDegree ≤ A.natDegree)
  | succ j =>
    have hne := hrun j (by omega)
    show (peeaSeq A B j % peeaSeq A B (j + 1)).degree ≤ (peeaSeq A B (j + 1)).degree
    exact (EuclideanDomain.mod_lt _ hne).le

lemma d4_quot_ne (A B : F[X]) (hAB : degZ B < degZ A) (k : ℕ)
    (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) (j : ℕ) (hj : j < k) :
    peeaQuot A B (j + 1) ≠ 0 := by
  show peeaSeq A B j / peeaSeq A B (j + 1) ≠ 0
  rw [Ne, Polynomial.div_eq_zero_iff (hrun j hj), not_lt]
  exact d4_deg_le A B hAB k hrun j hj

lemma d4_natDeg (A B : F[X]) (hAB : degZ B < degZ A) (k : ℕ)
    (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) (j : ℕ) (hj : j < k) :
    ((peeaQuot A B (j + 1)).natDegree : ℤ) = quotDeg A B (j + 1) := by
  show _ = degZ _
  unfold degZ; rw [if_neg (d4_quot_ne A B hAB k hrun j hj)]

theorem d3_main (A B : F[X]) (hAB : degZ B < degZ A) (i : ℕ) (hi : 1 ≤ i)
    (hrun : ∀ j < i, peeaSeq A B (j + 1) ≠ 0) :
    iterCycles A B i = 2 * quotDeg A B i + degRed A B i + quotDeg A B (i - 1) + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have hnd := d4_natDeg A B hAB (m + 1) hrun m (by omega)
  simp only [iterCycles, stage1, stage2, stage3, stage4, hnd, Nat.add_sub_cancel]
  ring

end OptDQI

open Polynomial in
theorem solution {F : Type*} [Field F] [Fintype F] (A B : F[X]) (hAB : OptDQI.degZ B < OptDQI.degZ A)
    (i : ℕ) (hi : 1 ≤ i) (hrun : ∀ j < i, OptDQI.peeaSeq A B (j + 1) ≠ 0) :
    OptDQI.iterCycles A B i =
      2 * OptDQI.quotDeg A B i + OptDQI.degRed A B i + OptDQI.quotDeg A B (i - 1) + 2 :=
  OptDQI.d3_main A B hAB i hi hrun
