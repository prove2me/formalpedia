-- Prove2me | solution 1 for LateralTheory.KummerTheory.RedPostPf.sec_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:00.123286+00:00
-- url     : https://prove2.me/submissions/aaa8c248-f0b3-4d4b-a57a-017a7c7dd034

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_65.hex_9b.Def_Development_EtaleCohomology_KummerTheory_RedPostPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedPostPf
open LateralTheory.KummerTheory.BockCut
variable {S R : Type} [CommRing S] [CommRing R]
namespace LateralTheory.KummerTheory.RedPostPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (a b : Sec F U) :
    Sec.map φ (a + b) = Sec.map φ a + Sec.map φ b := map_add _ _ _
end LateralTheory.KummerTheory.RedPostPf
