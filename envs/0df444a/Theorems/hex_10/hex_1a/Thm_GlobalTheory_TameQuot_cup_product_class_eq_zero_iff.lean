-- Prove2me | Theorems.hex_10.hex_1a.Thm_GlobalTheory_TameQuot_cup_product_class_eq_zero_iff
-- name    : GlobalTheory.TameQuot.cup_product_class_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:43:39.079154+00:00
-- url     : https://prove2.me/theorems/101a2e5c-fc27-5396-9c67-80124a4acbbd
-- title:
--   Tame Quot: cup product class eq zero iff
-- statement:
--   The Tame Quot construction uses the cup product class eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L643-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L643-L660

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false

theorem GlobalTheory.TameQuot.cup_product_class_eq_zero_iff {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (rho : Representation R Γ M)
    {M' : Type*} [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
    {P : Type*} [AddCommGroup P] [Module R P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [ContinuousConstSMul R P]
    (rho' : Representation R Γ M') (rhoP : Representation R Γ P)
    (b : M →ₗ[R] M' →ₗ[R] P) (hb : Continuous fun p : M × M' => b p.1 p.2)
    (hbe : ∀ g x y, b (rho g x) (rho' g y) = rhoP g (b x y)) (hc : ContAction rho')
    (x : Z1 rho) (y : Z1 rho') :
    cupProductH1H1 rho rho' rhoP b hb hbe hc (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = 0 ↔
      ∃ c : Γ → P, Continuous c ∧
        ∀ g h, rhoP g (c h) - c (g * h) + c g = b (x.1 g) (rho' g (y.1 h)) := by sorry
