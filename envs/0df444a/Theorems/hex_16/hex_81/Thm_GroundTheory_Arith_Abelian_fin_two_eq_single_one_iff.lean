-- Prove2me | Theorems.hex_16.hex_81.Thm_GroundTheory_Arith_Abelian_fin_two_eq_single_one_iff
-- name    : GroundTheory.Arith.Abelian.fin_two_eq_single_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:46.05613+00:00
-- url     : https://prove2.me/theorems/16812032-08ad-5eeb-8cca-0b66c7d5587c
-- title:
--   Abelian: fin two eq single one iff
-- statement:
--   The Abelian construction uses the fin two eq single one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L102-L105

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

theorem GroundTheory.Arith.Abelian.fin_two_eq_single_one_iff (d : Fin 2 →₀ ℕ) : d = Finsupp.single 1 (d 1) ↔ d 0 = 0 := by sorry
