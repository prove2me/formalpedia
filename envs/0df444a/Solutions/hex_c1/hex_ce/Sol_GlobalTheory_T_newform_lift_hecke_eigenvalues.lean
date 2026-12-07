-- Prove2me | solution 1 for GlobalTheory.T.newform_lift_hecke_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:06.292572+00:00
-- url     : https://prove2.me/submissions/781dd3fb-1e82-42f6-9d13-32896ec7c0be

import Mathlib
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvaluesStatement
import Theorems.hex_54.hex_87.Thm_GlobalTheory_CompanionTheory_RankinHecke_hecke_types_of_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.R.B0 → Ad3.R.C0 → Ad3.R.C1 → Ad3.R.F0b → Ad3.R.F1 → Ad3.R.AutomorphicLevelEquivariance → Ad3.R.HeckeSumLocalTranslates → Ad3.R.F3 := by
  first | exact @GlobalTheory.CompanionTheory.RankinHecke.hecke_types_of_lift | exact GlobalTheory.CompanionTheory.RankinHecke.hecke_types_of_lift | (intros; apply GlobalTheory.CompanionTheory.RankinHecke.hecke_types_of_lift <;> assumption)
end _root_.GlobalTheory.T
