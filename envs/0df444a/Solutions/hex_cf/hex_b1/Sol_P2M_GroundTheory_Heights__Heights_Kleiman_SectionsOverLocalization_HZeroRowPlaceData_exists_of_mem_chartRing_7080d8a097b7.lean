-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_exists_of_mem_chartRing_7080d8a097b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:09:53.176701+00:00
-- url     : https://prove2.me/submissions/47efbc10-483c-4941-a57b-59f97e8d1b3a

import Mathlib
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Theorems.hex_57.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_isMultiHomog_C_7c4b004323b6
import Theorems.hex_98.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_isMultiHomog_add_279a5544cad5
import Theorems.hex_db.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_isMultiHomog_mul_e057f8be9a20
import Theorems.hex_21.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_isMultiHomog_X_pow_c2496913109c
import Theorems.hex_51.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_isMultiHomog_prod_X_4583905acc3b
import Theorems.hex_e4.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_aeval_prod_X_71704aa0493c
import Theorems.hex_e5.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_prod_pow_add_3e6a6802781a
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc mIdealOver mConeMapOver
  chartRingOver quotPart)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
theorem _root_.solution (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {w : Ω}
    (hw : w ∈ chartRingOver S y c) :
    ∃ (b : K → ℕ) (h : MRingOver S ι), IsMultiHomog h b ∧ w = aeval y h / ∏ k, y ⟨k, c k⟩ ^ b k := by
  classical
  have hP : ∀ b : K → ℕ, ∏ k, y ⟨k, c k⟩ ^ b k ≠ 0 :=
    fun b => Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    refine ⟨Pi.single q.1 1, X q, by simpa using isMultiHomog_X_pow (S := S) q.1 q.2 1, ?_⟩
    rw [aeval_X, Finset.prod_eq_single q.1]
    · simp
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, pow_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | algebraMap r =>
    exact ⟨0, C r, isMultiHomog_C r, by simp⟩
  | add x x' _ _ h h' =>
    obtain ⟨b, p, hp, rfl⟩ := h
    obtain ⟨b', p', hp', rfl⟩ := h'
    refine ⟨b + b', p * ∏ k, X ⟨k, c k⟩ ^ b' k + p' * ∏ k, X ⟨k, c k⟩ ^ b k, ?_, ?_⟩
    · refine isMultiHomog_add (isMultiHomog_mul hp (isMultiHomog_prod_X c b')) ?_
      rw [add_comm b b']
      exact isMultiHomog_mul hp' (isMultiHomog_prod_X c b)
    · rw [map_add, map_mul, map_mul, aeval_prod_X, aeval_prod_X, prod_pow_add]
      field_simp [hP b, hP b']
  | mul x x' _ _ h h' =>
    obtain ⟨b, p, hp, rfl⟩ := h
    obtain ⟨b', p', hp', rfl⟩ := h'
    refine ⟨b + b', p * p', isMultiHomog_mul hp hp', ?_⟩
    rw [map_mul, prod_pow_add, div_mul_div_comm]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
