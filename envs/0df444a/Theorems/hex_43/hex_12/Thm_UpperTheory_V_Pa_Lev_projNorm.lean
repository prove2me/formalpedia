-- Prove2me | Theorems.hex_43.hex_12.Thm_UpperTheory_V_Pa_Lev_projNorm
-- name    : UpperTheory.V.Pa.Lev.projNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:56:49.858964+00:00
-- url     : https://prove2.me/theorems/4312d339-d239-56f0-a63f-0d15d0cc5c94
-- title:
--   Lev: proj Norm
-- statement:
--   The Lev construction uses the proj Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/ProjNorm.lean#L33-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/ProjNorm.lean#L33-L72

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_64.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ProjNorm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Pa.Lev.projNorm :
    ∀ (Λ G M : Type) [CommRing Λ] [Group G] [Fintype G] [AddCommGroup M] [Module Λ M] (ρ : Representation Λ G M), Module.Projective (MonoidAlgebra Λ G) ρ.asModule → (∀ m, (∀ g, ρ g m = m) → ∃ m', ∑ g, ρ g m' = m) ∧ ∀ S : Set G, Subgroup.closure S = ⊤ → ∀ m, ∑ g, ρ g m = 0 → m ∈ ⨆ g ∈ S, LinearMap.range (ρ g - 1) := by sorry
