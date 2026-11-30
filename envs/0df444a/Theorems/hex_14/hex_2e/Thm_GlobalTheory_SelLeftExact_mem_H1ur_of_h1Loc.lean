-- Prove2me | Theorems.hex_14.hex_2e.Thm_GlobalTheory_SelLeftExact_mem_H1ur_of_h1Loc
-- name    : GlobalTheory.SelLeftExact.mem_H1ur_of_h1Loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:49:23.548826+00:00
-- url     : https://prove2.me/theorems/142e86f4-0b73-521d-979b-57d487a24037
-- title:
--   Sel Left Exact: mem H1ur of h1 Loc
-- statement:
--   The Sel Left Exact construction uses the mem H1ur of h1 Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L80-L85

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
variable {Γ O Λ B' B : Type} [Group Γ] [TopologicalSpace Γ] [CommRing O] [CommRing Λ] [Algebra O Λ]
  [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B']
  [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B] {r : ℕ}

theorem GlobalTheory.SelLeftExact.mem_H1ur_of_h1Loc (ρ : Γ →* GL (Fin r) O) (κ : Γ →* Λˣ) (U J : Subgroup Γ) (f : B' →ₗ[Λ] B)
    (hf : Function.Injective f) (hJ : ∀ g ∈ J, ∀ m, repOn ρ κ B g m = m)
    (x : H1 ((repOn ρ κ B').comp U.subtype))
    (hx : h1MapSubgroup ρ κ U f x ∈ H1ur ((repOn ρ κ B).comp U.subtype) (J.subgroupOf U)) :
    x ∈ H1ur ((repOn ρ κ B').comp U.subtype) (J.subgroupOf U) := by sorry
