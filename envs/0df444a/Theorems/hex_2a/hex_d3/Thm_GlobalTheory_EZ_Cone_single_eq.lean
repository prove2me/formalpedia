-- Prove2me | Theorems.hex_2a.hex_d3.Thm_GlobalTheory_EZ_Cone_single_eq
-- name    : GlobalTheory.EZ.Cone.single_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:55.407334+00:00
-- url     : https://prove2.me/theorems/2ad3adc5-73fd-4fa5-aa33-79a2e8db868b
-- title:
--   Cone: single eq
-- statement:
--   The Cone construction uses the single eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L98-L102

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

theorem GlobalTheory.EZ.Cone.single_eq {a b n p : ℕ} (x : (op (Δ a), op (Δ b)) ⟶ (op (Δ n), op (Δ p))) (c : ℤ) :
    (Finsupp.single x c : bo a b ⟶ bo n p) = c • bop x.1.unop x.2.unop := by sorry
