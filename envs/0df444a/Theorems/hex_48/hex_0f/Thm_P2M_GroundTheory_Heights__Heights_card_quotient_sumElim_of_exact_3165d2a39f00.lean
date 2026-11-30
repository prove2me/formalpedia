-- Prove2me | Theorems.hex_48.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_card_quotient_sumElim_of_exact_3165d2a39f00
-- name    : P2M_GroundTheory_Heights__Heights_card_quotient_sumElim_of_exact_3165d2a39f00
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:44:38.896377+00:00
-- url     : https://prove2.me/theorems/480f52a4-bf92-4d68-a621-ece920f0ce01
-- title:
--   P2 M Ground Theory Heights  Heights card quotient sum Elim of exact 3165d2a39f00: P2 M Ground Theory Heights  Heights card quotient sum Elim of exact 3165d2a39f00
-- statement:
--   The P2 M Ground Theory Heights  Heights card quotient sum Elim of exact 3165d2a39f00 construction uses the P2 M Ground Theory Heights  Heights card quotient sum Elim of exact 3165d2a39f00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LinearIndependentSumElimOfExact.lean#L81-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LinearIndependentSumElimOfExact.lean#L81-L149

import Mathlib
import Definitions.hex_ae.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Extension
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_f0.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HermitianDual
import Definitions.hex_c9.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LinearIndependentSumElimOfExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField NumberField.ComplexEmbedding TensorProduct ComplexAt Matrix
open scoped ComplexOrder
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {A B C : Type*} [AddCommGroup A] [Module (𝓞 K) A] [AddCommGroup B] [Module (𝓞 K) B]
  [AddCommGroup C] [Module (𝓞 K) C] {i : A →ₗ[𝓞 K] B} {p : B →ₗ[𝓞 K] C}
variable {m n : Type*} [Fintype m] [Fintype n]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_card_quotient_sumElim_of_exact_3165d2a39f00 (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) {s' : m → A} {s'' : n → C} {u : n → B} (hu : ∀ j, p (u j) = s'' j)
    (hs'' : LinearIndependent (𝓞 K) s'') :
    Nat.card (B ⧸ Submodule.span (𝓞 K) (Set.range (Sum.elim (fun k ↦ i (s' k)) u))) =
      Nat.card (A ⧸ Submodule.span (𝓞 K) (Set.range s')) *
        Nat.card (C ⧸ Submodule.span (𝓞 K) (Set.range s'')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«card_quotient_sumElim_of_exact» := P2M_GroundTheory_Heights__Heights_card_quotient_sumElim_of_exact_3165d2a39f00
