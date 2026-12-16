-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_fifth_of_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:50.304186+00:00
-- url     : https://prove2.me/submissions/e0090a29-94aa-4873-a519-d573fa2f7b51

import Mathlib
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_00.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecondStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1b.hex_e6.Thm_GlobalTheory_CompanionTheory_RSPlane_measure_plane_eq_rows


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
theorem _root_.solution : Ad3.R.A2 → Ad3.R.A5 := by
  first | exact @GlobalTheory.CompanionTheory.RSPlane.measure_plane_eq_rows | exact GlobalTheory.CompanionTheory.RSPlane.measure_plane_eq_rows | (intros; apply GlobalTheory.CompanionTheory.RSPlane.measure_plane_eq_rows <;> assumption)
end _root_.GlobalTheory.T
