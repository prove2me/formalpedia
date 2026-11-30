-- Prove2me | Theorems.hex_0c.hex_5b.Thm_GroundTheory_Arith_Abelian_wAt_X_zero_eq
-- name    : GroundTheory.Arith.Abelian.wAt_X_zero_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:59.18023+00:00
-- url     : https://prove2.me/theorems/0c5ba6a5-d1ee-5d34-991b-2bff208fd2e2
-- title:
--   Abelian: w At X zero eq
-- statement:
--   The Abelian construction uses the w At X zero eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L398-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L398-L400

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.wAt_X_zero_eq : wAt W (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) =
    addSlope W * MvPowerSeries.X 0 + addIntercept W := by sorry
