-- Prove2me | solution 1 for GlobalTheory.T.whittaker_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:23.304201+00:00
-- url     : https://prove2.me/submissions/34dcde90-262e-486a-ac5e-ba73a112daff

import Mathlib
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_c6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishingStatement
import Theorems.hex_29.hex_42.Thm_GlobalTheory_CompanionTheory_WhNe_sNe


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
theorem _root_.solution : Ad3.SchwartzSpaceL2.SNe := by
  first | exact @GlobalTheory.CompanionTheory.WhNe.sNe | exact GlobalTheory.CompanionTheory.WhNe.sNe | (intros; apply GlobalTheory.CompanionTheory.WhNe.sNe <;> assumption)
end _root_.GlobalTheory.T
