-- Prove2me | Theorems.hex_37.hex_a5.Thm_GroundTheory_Arith_Abelian_single_le_fin_two_iff
-- name    : GroundTheory.Arith.Abelian.single_le_fin_two_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:45.99924+00:00
-- url     : https://prove2.me/theorems/37a5e6e9-84a4-5d49-a530-287aae5d176a
-- title:
--   Abelian: single le fin two iff
-- statement:
--   The Abelian construction uses the single le fin two iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L112-L113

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

theorem GroundTheory.Arith.Abelian.single_le_fin_two_iff (i : Fin 2) (d : Fin 2 →₀ ℕ) : Finsupp.single i 1 ≤ d ↔ 1 ≤ d i := by sorry
