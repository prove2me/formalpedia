-- Prove2me | solution 1 for GlobalTheory.PinchPoints.closedImmersion_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:21:25.719524+00:00
-- url     : https://prove2.me/submissions/bd4ad66f-3a52-4190-94dd-717bbf58596a

import Mathlib
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsOfSchemeOverArtinianFibreProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.PinchPoints
namespace GlobalTheory.PinchPoints
theorem _root_.solution {W X Y Z : Scheme.{0}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [IsClosedImmersion g] :
    IsClosedImmersion fst :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip inferInstance
end GlobalTheory.PinchPoints
