-- Prove2me | Theorems.hex_21.hex_3a.Thm_LateralTheory_KummerTheory_ExactPf_dd
-- name    : LateralTheory.KummerTheory.ExactPf.dd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:26:19.313447+00:00
-- url     : https://prove2.me/theorems/213adcbd-52d1-4959-8dc1-f8f301105c84
-- title:
--   Exact Pf: dd
-- statement:
--   The Exact Pf construction uses the dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExactPf.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExactPf.lean#L23-L27

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_31.hex_e6.Def_Development_EtaleCohomology_KummerTheory_ExactPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExactPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]

theorem LateralTheory.KummerTheory.ExactPf.dd (I : Cx R) (i j k : ℤ) {U : Scheme.{0}} (s : Sec (I.X i) U) :
    Sec.map (I.d j k) (Sec.map (I.d i j) s) = 0 := by sorry
