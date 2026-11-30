-- Prove2me | Theorems.hex_06.hex_ed.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_val_injective
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.val_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:02.250472+00:00
-- url     : https://prove2.me/theorems/06edac4f-fe71-5f49-83a7-69c8be72510a
-- title:
--   Max Ideal Point: val injective
-- statement:
--   The Max Ideal Point construction uses the val injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupIdeal.lean#L158-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupIdeal.lean#L158-L158

import Mathlib
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Definitions.hex_ed.hex_3b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupIdeal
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
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable {F : FormalGroup 𝒪}
open GroundTheory.Arith.Abelian.MaxIdealPoint
omit [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.val_injective : Function.Injective (val : MaxIdealPoint F → 𝒪) := by sorry
