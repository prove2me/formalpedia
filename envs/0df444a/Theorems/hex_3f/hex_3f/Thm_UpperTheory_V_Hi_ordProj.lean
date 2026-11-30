-- Prove2me | Theorems.hex_3f.hex_3f.Thm_UpperTheory_V_Hi_ordProj
-- name    : UpperTheory.V.Hi.ordProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:37.801892+00:00
-- url     : https://prove2.me/theorems/3f3f4ef8-22e4-4e15-bc96-1185e953d8cf
-- title:
--   Hi: ord Proj
-- statement:
--   The Hi construction uses the ord Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdProj.lean#L379-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdProj.lean#L379-L499

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
import Definitions.hex_de.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdLevel
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_DcSumEqOfMk
import Definitions.hex_b8.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi

theorem UpperTheory.V.Hi.ordProj :
    ∀ (Γ Ga Gp : Type) [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) (A : Type) [CommRing A] [IsCNL A] (m : ℕ) (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ), X.I.ContChar θ → ∀ (U V : Subgroup X.Ub) [(V.subgroupOf U).Normal], V ≤ U → V.relIndex U ≠ 0 → X.FinLevel U → X.Neat U → (∃ ρ : Representation A (U ⧸ V.subgroupOf U) (X.Ord τ θ V), (∀ (u : U) f, (ρ (u : U ⧸ V.subgroupOf U) f : X.Fn A m) = X.ra τ u f) ∧ Module.Projective (MonoidAlgebra A (U ⧸ V.subgroupOf U)) ρ.asModule) ∧ (X.Ord τ θ V).map (dc (X.ra τ) U V 1) = X.Ord τ θ U ∧ X.Ord τ θ V ⊓ LinearMap.ker (dc (X.ra τ) U V 1) = Submodule.span A {y | ∃ u ∈ U, ∃ f ∈ X.Ord τ θ V, y = X.ra τ u f - f} := by sorry
