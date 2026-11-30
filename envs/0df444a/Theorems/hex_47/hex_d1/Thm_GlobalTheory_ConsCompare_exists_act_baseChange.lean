-- Prove2me | Theorems.hex_47.hex_d1.Thm_GlobalTheory_ConsCompare_exists_act_baseChange
-- name    : GlobalTheory.ConsCompare.exists_act_baseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:08.984138+00:00
-- url     : https://prove2.me/theorems/47d135cb-e493-52bb-990d-7cc5db639257
-- title:
--   Cons Compare: exists act base Change
-- statement:
--   The Cons Compare construction uses the exists act base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L256-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L256-L323

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare

theorem GlobalTheory.ConsCompare.exists_act_baseChange : ∀ (O B X M : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing B] [IsDomain B] [Algebra O B] [Finite X] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M] (T : Subalgebra O (X → O)) (T₁ : Subalgebra B (X → B)) (act : T →ₐ[O] Module.End O M), Function.Injective (algebraMap O B) → Subalgebra.toSubmodule T₁ = Submodule.span B ((fun (f : X → O) (x : X) => algebraMap O B (f x)) '' (T : Set (X → O))) → Function.Injective act → ∃ act₁ : T₁ →ₐ[B] Module.End B (B ⊗[O] M), Function.Injective act₁ ∧ ∀ (f : T) (f₁ : T₁), (∀ x, (f₁ : X → B) x = algebraMap O B ((f : X → O) x)) → act₁ f₁ = (act f).baseChange B := by sorry
