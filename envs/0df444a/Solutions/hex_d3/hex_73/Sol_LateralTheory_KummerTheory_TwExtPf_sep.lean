-- Prove2me | solution 1 for LateralTheory.KummerTheory.TwExtPf.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:49.286018+00:00
-- url     : https://prove2.me/submissions/571214e5-75c3-4276-ae09-c1789a9a8ea6

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_90.hex_09.Def_Development_EtaleCohomology_KummerTheory_TwExtPf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwExtPf
namespace LateralTheory.KummerTheory.TwExtPf
theorem _root_.solution {M : Shv ℤ} {U : Scheme.{0}} (x y : Sec M U)
    (h : Loc U fun V g => Sec.res g x = Sec.res g y) : x = y := by
  obtain ⟨S, hS, hP⟩ := h
  exact Sheaf.isSeparated M U S hS x y (fun V g hg => hP _ g hg)
end LateralTheory.KummerTheory.TwExtPf
