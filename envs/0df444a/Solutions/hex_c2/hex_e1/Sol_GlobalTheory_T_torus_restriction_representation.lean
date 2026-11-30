-- Prove2me | solution 1 for GlobalTheory.T.torus_restriction_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:34.62481+00:00
-- url     : https://prove2.me/submissions/73ea3e56-2e29-4d01-9e5e-3985bc48cda8

import Mathlib
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRestrictionRepresentation
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_df.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRestrictionRepresentationStatement
import Theorems.hex_53.hex_27.Thm_GlobalTheory_CompanionTheory_RgTorus_rhoTorus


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
theorem _root_.solution : PositivityTheory.RgDs.K.RhoTorus := by
  first | exact @GlobalTheory.CompanionTheory.RgTorus.rhoTorus | exact GlobalTheory.CompanionTheory.RgTorus.rhoTorus | (intros; apply GlobalTheory.CompanionTheory.RgTorus.rhoTorus <;> assumption)
end _root_.GlobalTheory.T
