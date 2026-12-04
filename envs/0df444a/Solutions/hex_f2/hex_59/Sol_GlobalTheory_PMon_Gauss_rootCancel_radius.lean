-- Prove2me | solution 1 for GlobalTheory.PMon.Gauss.rootCancel_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:24:12.649487+00:00
-- url     : https://prove2.me/submissions/b27f1f7a-7925-4032-9998-ada198246e34

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_02.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvex
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisRadiusPosDefiniteStatement
import Definitions.hex_85.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisMulEqZeroStatement
import Definitions.hex_df.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisTeichmullerTiltSubEqOneStatement
import Definitions.hex_6d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinearStatement
import Definitions.hex_4e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrbitClassTrivial
import Definitions.hex_b6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationAtRadiusConcaveContSlopeStatement
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationRadiusLawsStatement
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerFurther
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerPowEqOfFrobeniusRatioStatement
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUntiltSubEqOneOfPowFixed
import Definitions.hex_e2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootCancelPowEqSelfAcrisGaussNorm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
namespace GlobalTheory.PMon.Gauss
theorem _root_.solution (l : ℕ) [Fact l.Prime] {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (l : ℝ)⁻¹ ≤ (l : ℝ) ^ (-r) ∧ (l : ℝ) ^ (-r) < 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  constructor
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl.le (by linarith)
  · exact Real.rpow_lt_one_of_one_lt_of_neg hl (by linarith)
end GlobalTheory.PMon.Gauss
