-- Prove2me | Theorems.hex_3c.hex_28.Thm_GlobalTheory_EZ_Cone_key0
-- name    : GlobalTheory.EZ.Cone.key0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:32.603458+00:00
-- url     : https://prove2.me/theorems/3c2838ec-1f0f-583a-bbbb-bb0335a3ff46
-- title:
--   Cone: key0
-- statement:
--   The Cone construction uses the key0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L120-L130

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Cone
local notation "Δ" n => SimplexCategory.mk n

theorem GlobalTheory.EZ.Cone.key0 {a b : ℕ} (α : (Δ 0) ⟶ (Δ a)) (β : (Δ 0) ⟶ (Δ b)) :
    cone a b 0 (bop α β) ≫ dD 1 0 = bop α β - bop (idc a 0) (idc b 0) := by sorry
