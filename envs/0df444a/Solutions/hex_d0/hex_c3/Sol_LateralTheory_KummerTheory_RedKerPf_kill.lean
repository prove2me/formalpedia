-- Prove2me | solution 1 for LateralTheory.KummerTheory.RedKerPf.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:51.263322+00:00
-- url     : https://prove2.me/submissions/c83e16a2-9f53-441c-a2ef-2f8fb78b8109

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_ab.hex_f3.Def_Development_EtaleCohomology_KummerTheory_RedKerPf
import Theorems.hex_da.hex_3e.Thm_LateralTheory_KummerTheory_RedKerPf_killTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedKerPf
open LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.RedKerPf
theorem _root_.solution {q : ℕ} {i : ℤ} {U : Scheme.{0}} (x : Sec (TZ q i) U) : q • x = 0 := killTw (i := i) x
end LateralTheory.KummerTheory.RedKerPf
