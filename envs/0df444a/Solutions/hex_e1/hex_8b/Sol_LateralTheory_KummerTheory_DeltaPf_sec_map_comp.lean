-- Prove2me | solution 1 for LateralTheory.KummerTheory.DeltaPf.sec_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:28:12.40532+00:00
-- url     : https://prove2.me/submissions/23e52b00-eadf-404f-b241-a38983339520

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.DeltaPf
theorem _root_.solution {F G K : Shv R} (φ : F ⟶ G) (ψ : G ⟶ K) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := rfl
end LateralTheory.KummerTheory.DeltaPf
