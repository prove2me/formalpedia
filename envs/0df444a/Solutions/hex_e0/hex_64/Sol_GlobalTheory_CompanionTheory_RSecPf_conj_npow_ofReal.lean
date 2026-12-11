-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSecPf.conj_npow_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:57:31.786965+00:00
-- url     : https://prove2.me/submissions/0b01156c-1db9-49a7-9339-751aa82a0246

import Mathlib
import Definitions.hex_10.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFamilyHeightBoundStatement
import Definitions.hex_ca.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightRightTranslateCompactBoundStatement
import Definitions.hex_00.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrableStatement
import Definitions.hex_d3.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerIntegrableWeylOrbitStatement
import Definitions.hex_7c.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnDifferentiableOnIntegralStatement
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterContinuousUnitStatement
import Definitions.hex_f4.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftCommutesLeviEmbeddingStatement
import Definitions.hex_29.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientLeviEquivarianceStatement
import Definitions.hex_b8.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftUnipotentLeviCommutatorStatement
import Definitions.hex_64.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvarianceStatement
import Definitions.hex_93.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterQuadraticTraceStatement
import Definitions.hex_e7.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviFactorStatement
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_5b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulRight
import Definitions.hex_92.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeights
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSecPf
variable {D : D7} {n ρ p : ℕ}
variable {hn : ρ + p = n} (M : Maps D hn) (m : Meas D ρ p) {ψ : AddChar (AF D.host.F) ℂ} (b₀ : HermE D ρ)
namespace GlobalTheory.CompanionTheory.RSecPf
theorem _root_.solution (r : ℝ≥0) (t : ℝ) : conj (npow r (t : ℂ)) = npow r (t : ℂ) := by
  unfold npow
  rw [← Complex.ofReal_cpow (NNReal.coe_nonneg r), Complex.conj_ofReal]
end GlobalTheory.CompanionTheory.RSecPf
