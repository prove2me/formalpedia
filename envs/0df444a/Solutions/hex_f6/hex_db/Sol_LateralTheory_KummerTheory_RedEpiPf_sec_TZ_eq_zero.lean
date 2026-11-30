-- Prove2me | solution 1 for LateralTheory.KummerTheory.RedEpiPf.sec_TZ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:29.184223+00:00
-- url     : https://prove2.me/submissions/cae904cb-d2ce-4b72-9c9c-018968e4108a

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_cd.hex_54.Def_Development_EtaleCohomology_KummerTheory_RedEpiPf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedEpiPf
open LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.RedEpiPf
theorem _root_.solution {q : ℕ} (hq : q = 1) (i : ℤ) {V : Scheme.{0}} (x : Sec (TZ q i) V) : x = 0 := by
  subst hq
  have : Subsingleton (Sec (tw 1 i) V) := Module.subsingleton (ULift.{1} (ZMod 1)) _
  exact Subsingleton.elim (α := Sec (tw 1 i) V) x 0
end LateralTheory.KummerTheory.RedEpiPf
