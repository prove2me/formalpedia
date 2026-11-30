-- Prove2me | Theorems.hex_46.hex_af.Thm_GlobalTheory_OneFunctional_dual_eq_zero_of_map_eq_zero
-- name    : GlobalTheory.OneFunctional.dual_eq_zero_of_map_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:07:00.357699+00:00
-- url     : https://prove2.me/theorems/46af51e8-6300-5ce8-9cf6-4f75c965cba8
-- title:
--   One Functional: dual eq zero of map eq zero
-- statement:
--   The One Functional construction uses the dual eq zero of map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorRepresentationIntertwinerCompat.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorRepresentationIntertwinerCompat.lean#L36-L57

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_33.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorRepresentationIntertwinerCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional

theorem GlobalTheory.OneFunctional.dual_eq_zero_of_map_eq_zero {U W X Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (p : U →ₗ[ℂ] X) (q : W →ₗ[ℂ] Y)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (l : Module.Dual ℂ (U ⊗[ℂ] W))
    (h1 : ∀ u w, p u = 0 → l (u ⊗ₜ w) = 0) (h2 : ∀ u w, q w = 0 → l (u ⊗ₜ w) = 0) (z : U ⊗[ℂ] W)
    (hz : TensorProduct.map p q z = 0) : l z = 0 := by sorry
