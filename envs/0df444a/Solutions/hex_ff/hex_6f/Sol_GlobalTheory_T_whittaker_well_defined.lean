-- Prove2me | solution 1 for GlobalTheory.T.whittaker_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:37.421826+00:00
-- url     : https://prove2.me/submissions/2e2fb6b3-fdde-44da-aa72-0b827dc73311

import Mathlib
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_bf.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefinedStatement
import Theorems.hex_83.hex_6d.Thm_GlobalTheory_CompanionTheory_WhittakerTorus_swd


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
theorem _root_.solution : Ad3.SchwartzSpaceL2.SWd := by
  first | exact @GlobalTheory.CompanionTheory.WhittakerTorus.swd | exact GlobalTheory.CompanionTheory.WhittakerTorus.swd | (intros; apply GlobalTheory.CompanionTheory.WhittakerTorus.swd <;> assumption)
end _root_.GlobalTheory.T
