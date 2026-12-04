-- Prove2me | solution 1 for GlobalTheory.T.density_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:12:57.536614+00:00
-- url     : https://prove2.me/submissions/6a590f9a-98d5-410f-a7a4-eaf96b91629c

import Mathlib
import Definitions.hex_13.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityIntegral
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_ef.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityIntegralStatement
import Theorems.hex_b4.hex_0e.Thm_GlobalTheory_CompanionTheory_SW_DensInt_density_identity_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.PfSWUS.SchInf.DensInt := by
  first | exact @GlobalTheory.CompanionTheory.SW.DensInt.density_identity_inf | exact GlobalTheory.CompanionTheory.SW.DensInt.density_identity_inf | (intros; apply GlobalTheory.CompanionTheory.SW.DensInt.density_identity_inf <;> assumption)
end _root_.GlobalTheory.T
