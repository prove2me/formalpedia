-- Prove2me | Theorems.hex_34.hex_f4.Thm_Formalism_L2_Col_double_sum_eq_of_filter_card
-- name    : Formalism.L2.Col.double_sum_eq_of_filter_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:30:00.010764+00:00
-- url     : https://prove2.me/theorems/34f45515-c01d-5b0e-bdba-051e44c805e6
-- title:
--   Col: double sum eq of filter card
-- statement:
--   The Col construction uses the double sum eq of filter card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardFilterNeighboursEqPaths.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardFilterNeighboursEqPaths.lean#L11-L30

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module

theorem Formalism.L2.Col.double_sum_eq_of_filter_card {α M : Type} [DecidableEq α] [AddCommMonoid M] (A A' : Finset α) (B B' : α → Finset α) (φ : α → M)
    (h : ∀ f, (A.filter fun e => f ∈ B e).card = (A'.filter fun e => f ∈ B' e).card) :
    ∑ e ∈ A, ∑ f ∈ B e, φ f = ∑ e ∈ A', ∑ f ∈ B' e, φ f := by sorry
