-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.norm_rho_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:56.990151+00:00
-- url     : https://prove2.me/submissions/ddfe3d74-1faf-4a96-a7cc-535c7ea6ac35

import Mathlib
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_63.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmicStatement
import Definitions.hex_04.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBoundsStatement
import Definitions.hex_bb.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBoundStatement
import Definitions.hex_f3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondWeightIntegralBound
import Theorems.hex_f3.hex_4b.Thm_GlobalTheory_CompanionTheory_DInt2_al_ne
import Theorems.hex_1f.hex_11.Thm_GlobalTheory_CompanionTheory_DInt2_norm_al_rpol_le
import Theorems.hex_6b.hex_cc.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_al_ne
import Theorems.hex_f6.hex_f8.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_al_rpol_le
import Theorems.hex_54.hex_af.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_al_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.LR Ad3.LR.DTr Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2
namespace GlobalTheory.CompanionTheory.DInt2
theorem _root_.solution (c d : Fin 2) (h : M22) (hd : 0 < (Matrix.of h).det) : ‖rho c d h‖ ≤ 1 := by
  have hA := al_ne h hd
  unfold rho
  rw [norm_div]
  exact div_le_one_of_le₀ (norm_al_rpol_le c d h) (norm_nonneg _)
end GlobalTheory.CompanionTheory.DInt2
