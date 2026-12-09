-- Prove2me | solution 1 for GlobalTheory.KernelIntegral.det_hQ_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:59.93957+00:00
-- url     : https://prove2.me/submissions/fa0418b0-f672-45d2-a4f0-0b1e5109ad90

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCurry
import Definitions.hex_cd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralFlagDensityFibreBoundedDomain
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorFlagDensityGlueLowerUnitriangular
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorBlockDecomposition
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralPiFibreMeasurePreserving
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingFlagFibreChartCoordinates
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUnitaryKernelLeExpPowEight
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a0.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExhA_det_re_le_one
import Theorems.hex_79.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExhA_det_re_pos_im
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open Matrix Formalism.DegreeFormula Formalism.MJ GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.KernelIntegral
namespace GlobalTheory.KernelIntegral
theorem _root_.solution {p q : ℕ} {Z : Matrix (Fin p) (Fin q) ℂ} (hZ : Z ∈ hcDom p q) :
    0 < (hQ Z).det.re ∧ (hQ Z).det.re ≤ 1 := by
  have hpd : (hQ Z).PosDef := hZ
  refine ⟨(ExhA.det_re_pos_im hpd).1, ?_⟩
  have h : hQ Z = 1 - Zᴴ * Zᴴᴴ := by rw [conjTranspose_conjTranspose]; rfl
  rw [h] at hpd ⊢
  exact ExhA.det_re_le_one hpd
end GlobalTheory.KernelIntegral
