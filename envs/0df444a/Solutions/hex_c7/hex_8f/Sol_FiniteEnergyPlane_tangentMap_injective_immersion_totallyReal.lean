-- Prove2me | solution 1 for FiniteEnergyPlane.tangentMap_injective_immersion_totallyReal
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:38:01.194555+00:00
-- url     : https://prove2.me/submissions/31c6efa5-0d11-45b8-aa90-7d1e1b581314

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Theorems.hex_49.hex_7c.Thm_FiniteEnergyPlane_isCompl_prod_map_tangent
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem tangentMap_injective_immersion_totallyReal_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) :
    ContDiffOn ℝ ∞ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    Set.InjOn (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    (∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective
      (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p)) ∧
    ∀ J : E → E →L[ℝ] E, ∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective (J (f p.1)) →
      IsCompl (LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E))
        ((LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E)).map (J (f p.1) : E →ₗ[ℝ] E)) →
      IsCompl (LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E))
        ((LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E)).map
          ((((J (f p.1)).comp (ContinuousLinearMap.fst ℝ E E)).prod
            ((J (f p.1)).comp (ContinuousLinearMap.snd ℝ E E) +
              (fderiv ℝ J (f p.1) (fderiv ℝ f p.1 p.2)).comp (ContinuousLinearMap.fst ℝ E E)) :
            E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) := by
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (le_of_eq (by norm_cast))
  have hfd : ∀ p ∈ U ×ˢ (Set.univ : Set F), ∀ q : F × F,
      fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p q =
        (fderiv ℝ f p.1 q.1, fderiv ℝ f p.1 q.2 + fderiv ℝ (fderiv ℝ f) p.1 q.1 p.2) := by
    intro p hp q
    have h1 : HasFDerivAt f (fderiv ℝ f p.1) p.1 :=
      ((hf.contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p.1) p.1 :=
      ((hf'.contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by simp)).hasFDerivAt
    have h3 := (h1.comp p hasFDerivAt_fst).prodMk
      ((h2.comp p hasFDerivAt_fst).clm_apply (hasFDerivAt_snd (p := p)))
    have h4 : fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p = _ := h3.fderiv
    rw [h4]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun p : F × F => f p.1) (U ×ˢ Set.univ) :=
      hf.comp contDiffOn_fst fun p hp => hp.1
    have h2 : ContDiffOn ℝ ∞ (fun p : F × F => fderiv ℝ f p.1) (U ×ˢ Set.univ) :=
      hf'.comp contDiffOn_fst fun p hp => hp.1
    exact h1.prodMk (h2.clm_apply contDiffOn_snd)
  · rintro ⟨y, η⟩ hp ⟨y', η'⟩ hp' h
    have h1 : y = y' := hfinj hp.1 hp'.1 (Prod.ext_iff.1 h).1
    subst h1
    exact Prod.ext rfl (hfimm y hp.1 (Prod.ext_iff.1 h).2)
  · intro p hp a b hab
    rw [hfd p hp, hfd p hp] at hab
    have h1 : a.1 = b.1 := hfimm p.1 hp.1 (Prod.ext_iff.1 hab).1
    have h2 := (Prod.ext_iff.1 hab).2
    simp only [h1, add_left_inj] at h2
    exact Prod.ext h1 (hfimm p.1 hp.1 h2)
  · intro J p hp hJinj hcompl
    set A : E →L[ℝ] E := J (f p.1) with hA
    set N : E →L[ℝ] E := fderiv ℝ J (f p.1) (fderiv ℝ f p.1 p.2) with hN
    set T : Submodule ℝ E := LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E) with hT
    obtain ⟨Q, hQ⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f p.1 : F →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.2 (hfimm p.1 hp.1))
    have hQ' : ∀ a, Q (fderiv ℝ f p.1 a) = a := fun a => DFunLike.congr_fun hQ a
    set M : E →L[ℝ] E :=
      (((fderiv ℝ (fderiv ℝ f) p.1).flip p.2).comp (LinearMap.toContinuousLinearMap Q)) with hM
    have hM' : ∀ a, M (fderiv ℝ f p.1 a) = fderiv ℝ (fderiv ℝ f) p.1 a p.2 := fun a => by
      simp [hM, hQ' a]
    let e : (E × E) ≃ₗ[ℝ] (E × E) :=
      { toFun := fun q => (q.1, q.2 + M q.1)
        map_add' := fun q r => by
          refine Prod.ext rfl ?_
          simp only [Prod.snd_add, Prod.fst_add, map_add]; abel
        map_smul' := fun c q => by
          refine Prod.ext rfl ?_
          simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_add, RingHom.id_apply]
        invFun := fun q => (q.1, q.2 - M q.1)
        left_inv := fun q => by simp
        right_inv := fun q => by simp }
    have he : ∀ q, e q = (q.1, q.2 + M q.1) := fun q => rfl
    have hbase := isCompl_prod_map_tangent A (A.comp M + N - M.comp A) hJinj T hcompl
    have h2 := (Submodule.orderIsoMapComap e).isCompl hbase
    have hW : LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
        F × F →ₗ[ℝ] E × E) = (T.prod T).map (e : (E × E) →ₗ[ℝ] (E × E)) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        refine ⟨(fderiv ℝ f p.1 q.1, fderiv ℝ f p.1 q.2), ⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩, ?_⟩
        show e _ = fderiv ℝ _ p q
        rw [hfd p hp, he]
        simp only [hM']
      · rintro ⟨⟨_, _⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩
        refine ⟨(a, b), ?_⟩
        show fderiv ℝ _ p (a, b) = e _
        rw [hfd p hp, he]
        simp only [ContinuousLinearMap.coe_coe, hM']
    rw [hW]
    have h3 : IsCompl ((T.prod T).map (e : (E × E) →ₗ[ℝ] (E × E))) (((T.prod T).map
      (((A.comp (ContinuousLinearMap.fst ℝ E E)).prod (A.comp (ContinuousLinearMap.snd ℝ E E) +
        (A.comp M + N - M.comp A).comp (ContinuousLinearMap.fst ℝ E E)) :
          E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)).map (e : (E × E) →ₗ[ℝ] (E × E))) := h2
    refine (congrArg (IsCompl _) ?_).mpr h3
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun q => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      map_add]
    refine Prod.ext rfl ?_
    simp only
    abel
end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) :
    ContDiffOn ℝ ∞ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    Set.InjOn (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    (∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective
      (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p)) ∧
    ∀ J : E → E →L[ℝ] E, ∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective (J (f p.1)) →
      IsCompl (LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E))
        ((LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E)).map (J (f p.1) : E →ₗ[ℝ] E)) →
      IsCompl (LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E))
        ((LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E)).map
          ((((J (f p.1)).comp (ContinuousLinearMap.fst ℝ E E)).prod
            ((J (f p.1)).comp (ContinuousLinearMap.snd ℝ E E) +
              (fderiv ℝ J (f p.1) (fderiv ℝ f p.1 p.2)).comp (ContinuousLinearMap.fst ℝ E E)) :
            E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) :=
  tangentMap_injective_immersion_totallyReal_aux f U hU hf hfinj hfimm
