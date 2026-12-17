-- Prove2me | solution 1 for GlobalTheory.ArchLim.CurvFam.opNorm_chg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:15.112048+00:00
-- url     : https://prove2.me/submissions/e2e0b4ab-4b61-4d50-a1cc-5c4b728012ee

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotential
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_66.hex_92.Thm_GlobalTheory_HermFrame_form_mulVec
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.CurvFam
open Matrix Filter Topology GlobalTheory.HermFrame ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FinChart
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ComplexOrder ContDiff
namespace GlobalTheory.ArchLim.CurvFam
theorem _root_.solution {q : Type} [Fintype q] [DecidableEq q] {K T : Matrix q q ℂ} (hK : K.PosDef) (hT : IsUnit T.det)
    (F : Matrix q q ℂ) : opNorm (Tᵀ * K * Tᴴᵀ) (Tᵀ * K * Tᴴᵀ) (T⁻¹ * F * T) ≤ opNorm K K F := by
  have e : ∀ v, gnorm (Tᵀ * K * Tᴴᵀ) v = gnorm K (T *ᵥ v) := fun v => by
    rw [gnorm, gnorm, form_mulVec, form]
  refine opNorm_le_of_bound (opNorm_nonneg _ _ _) fun v => ?_
  rw [e, e, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hT, Matrix.one_mul, ← mulVec_mulVec]
  exact gnorm_mulVec_le hK hK.posSemidef _ _
end GlobalTheory.ArchLim.CurvFam
