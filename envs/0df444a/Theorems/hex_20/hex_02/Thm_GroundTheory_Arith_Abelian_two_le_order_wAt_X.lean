-- Prove2me | Theorems.hex_20.hex_02.Thm_GroundTheory_Arith_Abelian_two_le_order_wAt_X
-- name    : GroundTheory.Arith.Abelian.two_le_order_wAt_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:45.123295+00:00
-- url     : https://prove2.me/theorems/2002ec53-9954-504e-bafa-d86ad0143c09
-- title:
--   Abelian: two le order w At X
-- statement:
--   The Abelian construction uses the two le order w At X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L313-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L313-L322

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
variable {τ : Type*}

theorem GroundTheory.Arith.Abelian.two_le_order_wAt_X (i : Fin 2) :
    (2 : ℕ∞) ≤ MvPowerSeries.order (wAt W (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) := by sorry
