-- Prove2me | solution 1 for GlobalTheory.TensorIrr.exists_elem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:58:33.699693+00:00
-- url     : https://prove2.me/submissions/c38e981f-d969-4e5c-af2e-364b613ca0c1

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_89.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientSpaceStableEqBotOrTop
import Theorems.hex_eb.hex_46.Thm_GlobalTheory_TensorIrr_bSq_coe
import Theorems.hex_30.hex_fb.Thm_GlobalTheory_TensorIrr_exists_op
import Theorems.hex_39.hex_32.Thm_GlobalTheory_TensorIrr_tenAt_apply
import Theorems.hex_fa.hex_67.Thm_GlobalTheory_TensorIrr_ten_update_ssB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorIrr
open Formalism.L2.DIV
variable {K : Type} [Field K] {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (lam : ι → DomWeight n)
    (H : ∀ τ, ∀ φ : nablaSq K n (lam τ) →ₗ[K] nablaSq K n (lam τ), ∃ (s : Finset (GL (Fin n) K)) (c : GL (Fin n) K → K),
      ∀ f : nablaSq K n (lam τ), (φ f : MvPolynomial (Fin n × Fin n) K) = ∑ g ∈ s, c g • sqAct K n (lam τ) g f)
    (W : Submodule K (VV K lam)) (hW : ∀ g : ι → GL (Fin n) K, ∀ w ∈ W, rhoK lam g w ∈ W)
    (τ₀ : ι) (a b : Formalism.GradedWeylDivisibility.ssIdx n n (lam τ₀).natW) :
    ∃ T : VV K lam →ₗ[K] VV K lam, (∀ w ∈ W, T w ∈ W) ∧ ∀ k : VVIdx lam,
      T (bVV K lam k) = if k τ₀ = a then bVV K lam (Function.update k τ₀ b) else 0 := by
  obtain ⟨T, hTW, hT⟩ := exists_op lam τ₀ (elemOp (lam τ₀) a b) (H τ₀ _) W hW
  refine ⟨T, hTW, fun k => Subtype.ext ?_⟩
  rw [hT k]
  have e : (elemOp (K := K) (lam τ₀) a b (bSq (lam τ₀) (k τ₀)) : MvPolynomial (Fin n × Fin n) K) =
      (if k τ₀ = a then (1 : K) else 0) • ssB K (lam τ₀).natW b := by
    simp only [elemOp, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Submodule.coe_smul, bSq_coe]
  rw [e, ← tenAt_apply, map_smul, tenAt_apply, ten_update_ssB]
  split_ifs <;> simp
