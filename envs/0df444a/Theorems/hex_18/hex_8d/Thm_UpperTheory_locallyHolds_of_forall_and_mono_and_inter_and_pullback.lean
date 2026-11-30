-- Prove2me | Theorems.hex_18.hex_8d.Thm_UpperTheory_locallyHolds_of_forall_and_mono_and_inter_and_pullback
-- name    : UpperTheory.locallyHolds_of_forall_and_mono_and_inter_and_pullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:26.686506+00:00
-- url     : https://prove2.me/theorems/188dcbfc-b7fb-54dc-aaaf-7ca5a175bb8f
-- title:
--   Upper Theory: locally Holds of forall and mono and inter and pullback
-- statement:
--   The Upper Theory construction uses the locally Holds of forall and mono and inter and pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LocallyHoldsOfForallAndMonoAndInterAndPullback.lean#L35-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LocallyHoldsOfForallAndMonoAndInterAndPullback.lean#L35-L94

import Mathlib
import Definitions.hex_9c.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LocallyExactCech
import Definitions.hex_6d.hex_6e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyHoldsOfForallAndMonoAndInterAndPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite UpperTheory.Et

theorem UpperTheory.locallyHolds_of_forall_and_mono_and_inter_and_pullback :
    ∀ (τ : GrothendieckTopology Scheme.{0}),
    (∀ (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), (∀ V g, P V g) → LocT τ U P) ∧
    (∀ (U : Scheme.{0}) (P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), LocT τ U P → (∀ V g, P V g → Q V g) → LocT τ U Q) ∧
    (∀ (U : Scheme.{0}) (P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), LocT τ U P → LocT τ U Q → LocT τ U fun V g => P V g ∧ Q V g) ∧
    (∀ (U W : Scheme.{0}) (k : W ⟶ U) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), LocT τ U P → LocT τ W fun V g => P V (g ≫ k)) ∧
    (∀ (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), LocT τ U (fun V g => LocT τ V fun W k => P W (k ≫ g)) → LocT τ U P) ∧
    (∀ (U : Scheme.{0}) (ι : Type 1) (s : Finset ι) (P : ι → ∀ V : Scheme.{0}, (V ⟶ U) → Prop), (∀ i ∈ s, LocT τ U (P i)) → LocT τ U fun V g => ∀ i ∈ s, P i V g) ∧
    (∀ (R : Type) [CommRing R] (M : PMod R), Presheaf.IsSheaf τ M → ∀ (U : Scheme.{0}) (z : sec M U), (LocT τ U fun _ g => rs M g z = 0) → z = 0) ∧
    (∀ (R : Type) [CommRing R] (M N : PMod R) (α : M ⟶ N), Presheaf.IsSheaf τ M → Presheaf.IsSheaf τ N → ∀ (U : Scheme.{0}), (∀ (V : Scheme.{0}) (_ : V ⟶ U), Function.Injective (ap α (U := V))) → ∀ z : sec N U, (LocT τ U fun V g => ∃ y : sec M V, ap α y = rs N g z) → ∃ y : sec M U, ap α y = z) := by sorry
