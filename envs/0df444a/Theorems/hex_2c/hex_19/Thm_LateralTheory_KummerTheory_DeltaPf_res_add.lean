-- Prove2me | Theorems.hex_2c.hex_19.Thm_LateralTheory_KummerTheory_DeltaPf_res_add
-- name    : LateralTheory.KummerTheory.DeltaPf.res_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:26:58.701576+00:00
-- url     : https://prove2.me/theorems/2c19f4da-be8a-5654-a129-42d64cb6a5b7
-- title:
--   Delta Pf: res add
-- statement:
--   The Delta Pf construction uses the res add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L20-L21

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

theorem LateralTheory.KummerTheory.DeltaPf.res_add {F : Shv R} {V U : Scheme.{0}} (a : V ⟶ U) (x y : Sec F U) :
    Sec.res a (x + y) = Sec.res a x + Sec.res a y := by sorry
