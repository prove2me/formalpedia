-- Prove2me | Theorems.hex_42.hex_1b.Thm_UpperTheory_TNZ_Grp_P_exGrp_exists_idempotent_mul_natPow_of_mul
-- name    : UpperTheory.TNZ.Grp.P_exGrp.exists_idempotent_mul_natPow_of_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:17:04.805059+00:00
-- url     : https://prove2.me/theorems/421bb599-2384-5ca2-94a2-7ac48cbc2e10
-- title:
--   P ex Grp: exists idempotent mul nat Pow of mul
-- statement:
--   The P ex Grp construction uses the exists idempotent mul nat Pow of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L57-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L57-L149

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_71.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PExGrp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_exGrp

theorem UpperTheory.TNZ.Grp.P_exGrp.exists_idempotent_mul_natPow_of_mul {α : Type} (d : α → α → ℕ) (S : Finset α) :
    (∀ x ∈ S, d x x = 0) → (∀ x ∈ S, ∀ y ∈ S, d x y = d y x) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x z ≤ max (d x y) (d y z)) →
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ Good d l := by sorry
