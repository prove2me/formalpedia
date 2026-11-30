-- Prove2me | Theorems.hex_1a.hex_d2.Thm_GroundTheory_Arith_Abelian_wAt_ne_zero
-- name    : GroundTheory.Arith.Abelian.wAt_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:46.733669+00:00
-- url     : https://prove2.me/theorems/1ad28f6c-2100-5826-9ed2-03150513d790
-- title:
--   Abelian: w At ne zero
-- statement:
--   The Abelian construction uses the w At ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L438-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L438-L441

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

theorem GroundTheory.Arith.Abelian.wAt_ne_zero [IsDomain R] {τ : Type*} {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) (hu0 : u ≠ 0) : wAt W u ≠ 0 := by sorry
