-- Prove2me | Theorems.hex_38.hex_ce.Thm_GlobalTheory_ConsCompare_heckeEig_baseChange_ne_bot
-- name    : GlobalTheory.ConsCompare.heckeEig_baseChange_ne_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:24:03.504546+00:00
-- url     : https://prove2.me/theorems/38ce9ab5-592f-4fc3-b284-cad7ce7968f0
-- title:
--   Cons Compare: hecke Eig base Change ne bot
-- statement:
--   The Cons Compare construction uses the hecke Eig base Change ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L210-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L210-L254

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

theorem GlobalTheory.ConsCompare.heckeEig_baseChange_ne_bot : ∀ (O B X M : Type) [CommRing O] [IsDomain O] [CommRing B] [IsDomain B] [Algebra O B] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M] (T : Subalgebra O (X → O)) (T₁ : Subalgebra B (X → B)) (act : T →ₐ[O] Module.End O M) (act₁ : T₁ →ₐ[B] Module.End B (B ⊗[O] M)), Function.Injective (algebraMap O B) → Subalgebra.toSubmodule T₁ = Submodule.span B ((fun (f : X → O) (x : X) => algebraMap O B (f x)) '' (T : Set (X → O))) → (∀ (f : T) (f₁ : T₁), (∀ x, (f₁ : X → B) x = algebraMap O B ((f : X → O) x)) → act₁ f₁ = (act f).baseChange B) → ∀ x : X, heckeEig T act x ≠ ⊥ → heckeEig T₁ act₁ x ≠ ⊥ := by sorry
