-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:25:34.192029+00:00
-- url     : https://prove2.me/submissions/98a840e8-f181-40c3-8c8c-3e25370a67f2

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
import Theorems.hex_7a.hex_5e.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_sq_norm_D
import Theorems.hex_13.hex_5a.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_one_le_norm_D

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas
namespace UpperTheory.Esk.DiagonalIntegrandLemmas
theorem _root_.solution {A s : ℝ} (hA : A ≠ 0) (hs : 1 ≤ s) {k : ℕ} (hk : 4 ≤ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖(D A s x ^ k)⁻¹‖ ≤ K / (1 + x ^ 2) ^ 2 := by
  set m := min (A ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  refine ⟨(m ^ 2)⁻¹, by positivity, fun x => ?_⟩
  have h1 : m * (1 + x ^ 2) ≤ ‖D A s x‖ ^ 2 := by
    rw [sq_norm_D]
    have a1 := mul_le_mul_of_nonneg_right (min_le_left (A ^ 2) 1) (sq_nonneg x)
    have a2 := min_le_right (A ^ 2) 1
    nlinarith
  have h2 : ‖D A s x‖ ^ 4 ≤ ‖D A s x‖ ^ k := pow_le_pow_right₀ (one_le_norm_D hs x) hk
  have h3 : (m * (1 + x ^ 2)) ^ 2 ≤ ‖D A s x‖ ^ k := by
    calc (m * (1 + x ^ 2)) ^ 2 ≤ (‖D A s x‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = ‖D A s x‖ ^ 4 := by ring
      _ ≤ _ := h2
  rw [norm_inv, norm_pow]
  calc (‖D A s x‖ ^ k)⁻¹ ≤ ((m * (1 + x ^ 2)) ^ 2)⁻¹ := inv_anti₀ (by positivity) h3
    _ = (m ^ 2)⁻¹ / (1 + x ^ 2) ^ 2 := by rw [mul_pow, mul_inv, div_eq_mul_inv]
end UpperTheory.Esk.DiagonalIntegrandLemmas
