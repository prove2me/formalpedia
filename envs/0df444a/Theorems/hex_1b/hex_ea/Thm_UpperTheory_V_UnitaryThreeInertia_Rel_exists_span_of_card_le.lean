-- Prove2me | Theorems.hex_1b.hex_ea.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_exists_span_of_card_le
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.exists_span_of_card_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:21:08.704803+00:00
-- url     : https://prove2.me/theorems/1bea4adc-048b-4e93-81fa-7bf07e7f2c2b
-- title:
--   Rel: exists span of card le
-- statement:
--   The Rel construction uses the exists span of card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L170-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L170-L187

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel

theorem UpperTheory.V.UnitaryThreeInertia.Rel.exists_span_of_card_le {O M : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [AddCommGroup M]
    [Module O M] [Finite M] (hk : ∀ c ∈ maximalIdeal O, ∀ x : M, c • x = 0) (n : ℕ)
    (hc : Nat.card M ≤ Nat.card (ResidueField O) ^ n) :
    ∃ f : Fin n → M, Submodule.span O (Set.range f) = ⊤ := by sorry
