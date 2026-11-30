-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ExactLocPf.epi_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:31:24.291729+00:00
-- url     : https://prove2.me/submissions/ec64e889-0dd7-4110-9f07-b4f8c57dbbcb

import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Definitions.hex_bd.hex_68.Def_Development_EtaleCohomology_TateTwists_ExactLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ExactLocPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.ExactLocPf
theorem _root_.solution (S : ShortComplex (Shv R)) (hS : S.Exact) :
    Epi (kernel.lift S.g S.f S.zero) := by
  exact hS.epi_kernelLift
end LateralTheory.EtaleFoundations.ExactLocPf
