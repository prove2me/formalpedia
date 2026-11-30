-- Prove2me | Theorems.hex_0b.hex_ad.Thm_GroundTheory_Arith_Abelian_wAt_X_unit
-- name    : GroundTheory.Arith.Abelian.wAt_X_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:24:49.80892+00:00
-- url     : https://prove2.me/theorems/0badc2da-2bf2-5ff2-827d-545a4fb2d7ad
-- title:
--   Abelian: w At X unit
-- statement:
--   The Abelian construction uses the w At X unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L100-L101

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.wAt_X_unit : wAt W (PowerSeries.X : PowerSeries R) = formalW W := by sorry
