-- Prove2me | Theorems.hex_35.hex_a7.Thm_GlobalTheory_EZ_Cone_bop_comp
-- name    : GlobalTheory.EZ.Cone.bop_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:29.461511+00:00
-- url     : https://prove2.me/theorems/35a7951f-d649-504f-b056-cdeee1e306a5
-- title:
--   Cone: bop comp
-- statement:
--   The Cone construction uses the bop comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L74-L80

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

theorem GlobalTheory.EZ.Cone.bop_comp {n m p q r s : ℕ} (α : (Δ p) ⟶ (Δ n)) (β : (Δ q) ⟶ (Δ m)) (α' : (Δ r) ⟶ (Δ p))
    (β' : (Δ s) ⟶ (Δ q)) : bop α β ≫ bop α' β' = bop (α' ≫ α) (β' ≫ β) := by sorry
