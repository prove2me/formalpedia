-- Prove2me | Theorems.hex_34.hex_01.Thm_BaseChangeColon_prod_map_toMultiset
-- name    : BaseChangeColon.prod_map_toMultiset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:24:22.216405+00:00
-- url     : https://prove2.me/theorems/3401d886-4997-59dc-805d-7e871d10bb80
-- title:
--   Base Change Colon: prod map to Multiset
-- statement:
--   The Base Change Colon construction uses the prod map to Multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L68-L71

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.prod_map_toMultiset {A : Type} [CommMonoid A] (f : σ → A) (μ : σ →₀ ℕ) :
    (μ.toMultiset.map f).prod = μ.prod fun a k => f a ^ k := by sorry
