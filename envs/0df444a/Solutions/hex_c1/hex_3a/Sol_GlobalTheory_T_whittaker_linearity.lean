-- Prove2me | solution 1 for GlobalTheory.T.whittaker_linearity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:27.144477+00:00
-- url     : https://prove2.me/submissions/95d4ac37-a2bf-41d0-9ef8-ce6c0a1ed1fc

import Mathlib
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_a9.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearityStatement
import Theorems.hex_24.hex_ea.Thm_GlobalTheory_CompanionTheory_WhitLin_whittaker_linear_in_schwartz_bruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.SchwartzSpaceL2.SLin := by
  first | exact @GlobalTheory.CompanionTheory.WhitLin.whittaker_linear_in_schwartz_bruhat | exact GlobalTheory.CompanionTheory.WhitLin.whittaker_linear_in_schwartz_bruhat | (intros; apply GlobalTheory.CompanionTheory.WhitLin.whittaker_linear_in_schwartz_bruhat <;> assumption)
end _root_.GlobalTheory.T
