-- Prove2me | Theorems.hex_34.hex_a4.Thm_UpperTheory_TNZ_P_lamLevi_prod_ge
-- name    : UpperTheory.TNZ.P_lamLevi.prod_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:51:26.369423+00:00
-- url     : https://prove2.me/theorems/34a4e3d0-8d10-55aa-bd97-91316f616e7b
-- title:
--   P lam Levi: prod ge
-- statement:
--   The P lam Levi construction uses the prod ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamLevi.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamLevi.lean#L28-L42

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_dd.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamLevi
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
open UpperTheory.TNZ.P_lamLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.P_lamLevi.prod_ge (b : Fin G.s) :
    ∏ a : Fin G.s, (if b ≤ a then G.μ a / G.μnext a else 1) = G.μ b := by sorry
