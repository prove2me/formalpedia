-- Prove2me | Theorems.hex_47.hex_49.Thm_LateralTheory_KummerTheory_DeltaPf_res_neg
-- name    : LateralTheory.KummerTheory.DeltaPf.res_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:26:58.74336+00:00
-- url     : https://prove2.me/theorems/4749b77d-148b-51b9-a9f6-2ac9bb5cadca
-- title:
--   Delta Pf: res neg
-- statement:
--   The Delta Pf construction uses the res neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L24-L25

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

theorem LateralTheory.KummerTheory.DeltaPf.res_neg {F : Shv R} {V U : Scheme.{0}} (a : V ⟶ U) (x : Sec F U) :
    Sec.res a (-x) = -Sec.res a x := by sorry
