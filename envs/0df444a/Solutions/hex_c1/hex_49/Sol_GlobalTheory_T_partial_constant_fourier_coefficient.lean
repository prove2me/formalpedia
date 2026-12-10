-- Prove2me | solution 1 for GlobalTheory.T.partial_constant_fourier_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:50.456909+00:00
-- url     : https://prove2.me/submissions/a68262a7-189c-44e2-accd-81cb16bec8cd

import Mathlib
import Definitions.hex_0d.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantFourierCoefficient
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_b7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantFourierCoefficientStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_20.hex_f7.Thm_GlobalTheory_CompanionTheory_PcFc_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_38.hex_c7.Thm_GlobalTheory_PowEntryCommutator_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : MapsExist → PositivityTheory.PfSWUS.FourierZero → PcFc := by
  first | exact @GlobalTheory.CompanionTheory.PcFc.target | exact GlobalTheory.CompanionTheory.PcFc.target | (intros; apply GlobalTheory.CompanionTheory.PcFc.target <;> assumption)
end _root_.GlobalTheory.T
