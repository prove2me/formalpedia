-- Prove2me | solution 1 for GlobalTheory.Amp.StabNormal.stabiliser_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:21:31.096037+00:00
-- url     : https://prove2.me/submissions/6c2c61e3-da5f-44da-b2f5-9f1841e307e4

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_1b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerNormalFormBlockUnitriangular
import Theorems.hex_5b.hex_7c.Thm_GlobalTheory_Amp_StabNormal_isNormal0_iff
import Theorems.hex_e4.hex_e5.Thm_GlobalTheory_Amp_StabNormal_range_rEl
import Theorems.hex_4c.hex_cf.Thm_GlobalTheory_Amp_StabNormal_lebesgueCommonStabilizerNormalForm_full_eq
import Theorems.hex_44.hex_21.Thm_GlobalTheory_Amp_StabNormal_tz_last
import Theorems.hex_f0.hex_db.Thm_GlobalTheory_Amp_NfMid_inWb_bvec
import Theorems.hex_ae.hex_44.Thm_GlobalTheory_Amp_NfMid_inWb_mulVec
import Theorems.hex_da.hex_2c.Thm_GlobalTheory_Amp_NfMid_inv_mul_vec
import Theorems.hex_1e.hex_c3.Thm_GlobalTheory_Amp_NfMid_isNormal0_inv
import Theorems.hex_ca.hex_6c.Thm_GlobalTheory_Amp_NfMid_tz_eq
import Theorems.hex_de.hex_fc.Thm_GlobalTheory_Amp_RConj_lebR0_map_conjM_eq_of_isNormalZero
import Theorems.hex_77.hex_26.Thm_GlobalTheory_T_commonStabilizerSet_eq_range_normalForm
import Theorems.hex_98.hex_db.Thm_GlobalTheory_T_stabilizer_haar_unimodular_normal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabNormal
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabNormal
theorem _root_.solution : ∀ (k r : ℕ) (g₀ : Mat k r) (β : Fin r → ℕ), IsNormal k r β g₀ → Rset k r g₀ = Set.range (fun x : UTin β → ℂ => uEmb k r (upperIn β x)) ∧ IsClosedSub k r (Rset k r g₀) ∧ IsHaarOn (Rset k r g₀) (lebR k r β) ∧ IsUnimod (Rset k r g₀) (lebR k r β) ∧ IsNormal k r β g₀⁻¹ ∧ (lebR k r β).map (conjM g₀) = lebR k r β := by
  intro k r g₀ β hN
  obtain ⟨w, hw⟩ : ∃ w : Fin (2 * r + k + 1) → ℂ, w = bvec (wI k r (Fin.last k)) := ⟨_, rfl⟩
  have h0 : IsNormal0 k r le_rfl β 1 (g₀ *ᵥ w) w g₀ := (isNormal0_iff w).2 hN
  have hwW : inWb k r w := hw ▸ NfMid.inWb_bvec _
  have hzW : inWb k r (g₀ *ᵥ w) := NfMid.inWb_mulVec h0 hwW
  have hT : 0 < Tz k r (g₀ *ᵥ w) := by
    rw [← NfMid.tz_eq h0, hw]
    exact tz_last
  obtain ⟨hR, hC⟩ := GlobalTheory.T.commonStabilizerSet_eq_range_normalForm k r r le_rfl (g₀ *ᵥ w) w g₀ β 1 hzW hwW hT h0
  obtain ⟨hH, hU⟩ := GlobalTheory.T.stabilizer_haar_unimodular_normal k r r le_rfl (g₀ *ᵥ w) w g₀ β 1 hzW hwW hT h0
  have hM := RConj.lebR0_map_conjM_eq_of_isNormalZero k r r le_rfl (g₀ *ᵥ w) w g₀ β 1 hzW hwW hT h0
  rw [lebesgueCommonStabilizerNormalForm_full_eq] at hH hU hM
  rw [range_rEl] at hR
  refine ⟨hR, hC, hH, hU, ?_, hM⟩
  have hi := NfMid.isNormal0_inv h0
  rw [inv_one] at hi
  have hback : g₀⁻¹ *ᵥ (g₀ *ᵥ w) = w := NfMid.inv_mul_vec hN.1 w
  have hi' : IsNormal0 k r le_rfl β 1 (g₀⁻¹ *ᵥ (g₀ *ᵥ w)) (g₀ *ᵥ w) g₀⁻¹ := by
    rw [hback]
    exact hi
  exact (isNormal0_iff (g₀ *ᵥ w)).1 hi'
end GlobalTheory.Amp.StabNormal
