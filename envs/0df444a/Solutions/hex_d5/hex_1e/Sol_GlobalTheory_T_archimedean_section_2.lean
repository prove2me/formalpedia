-- Prove2me | solution 2 for GlobalTheory.T.archimedean_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:30.711867+00:00
-- url     : https://prove2.me/submissions/65bf9a64-90e0-489e-8b3d-fdb6cb96fcda

import Mathlib
import Definitions.hex_20.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSection
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_97.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSectionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6b.hex_ac.Thm_GlobalTheory_CompanionTheory_SecInf_secInf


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
theorem _root_.solution : PositivityTheory.PfSWUS.SchInf.SecInf := by
  first | exact @GlobalTheory.CompanionTheory.SecInf.secInf | exact GlobalTheory.CompanionTheory.SecInf.secInf | (intros; apply GlobalTheory.CompanionTheory.SecInf.secInf <;> assumption)
end _root_.GlobalTheory.T
