-- Prove2me | solution 1 for GlobalTheory.HilbAff.appLE_congr_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:04:02.684784+00:00
-- url     : https://prove2.me/submissions/d2aa44cf-ae24-4d1a-a6c3-76ec40ca4b13

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_b8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapRestrictBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
open GlobalTheory GlobalTheory.HilbAff
namespace GlobalTheory.HilbAff
theorem _root_.solution {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U) : f.appLE U V e₁ = g.appLE U V e₂ := by
  subst h; rfl
end GlobalTheory.HilbAff
