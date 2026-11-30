-- Prove2me | Theorems.hex_01.hex_60.Thm_GlobalTheory_EZ_Cone_key
-- name    : GlobalTheory.EZ.Cone.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:30.545237+00:00
-- url     : https://prove2.me/theorems/0160628b-2959-5435-9c9b-12b356dd3e9e
-- title:
--   Cone: key
-- statement:
--   The Cone construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L108-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L108-L118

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

theorem GlobalTheory.EZ.Cone.key {a b n : ℕ} (α : (Δ (n + 1)) ⟶ (Δ a)) (β : (Δ (n + 1)) ⟶ (Δ b)) :
    cone a b (n + 1) (bop α β) ≫ dD (n + 2) (n + 1) = bop α β - cone a b n (bop α β ≫ dD (n + 1) n) := by sorry
