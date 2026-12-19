-- Prove2me | solution 1 for MangasarianFJ.GenFJ.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T12:50:53.769815+00:00
-- url     : https://prove2.me/submissions/27208e6d-7952-437a-b24f-194e4d3f806a

import Mathlib
set_option autoImplicit false
namespace MangasarianFJ.GenFJ

theorem dual_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (g : Fin k → E) (hg : LinearIndependent ℝ g)
    (c : Fin k → ℝ) : ∃ v : E, ∀ j, inner ℝ v (g j) = c j := by
  classical
  have hinj : Function.Injective (Fintype.linearCombination ℝ g) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hg
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℝ g) (LinearMap.ker_eq_bot.mpr hinj)
  let φ : E →ₗ[ℝ] ℝ := ∑ i, c i • (LinearMap.proj i ∘ₗ S)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap φ), fun j => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have h1 : S (g j) = Pi.single j 1 := by
    have := congrArg (fun L => L (Pi.single j (1:ℝ))) hS
    simpa [Fintype.linearCombination_apply_single] using this
  simp [φ, h1, Pi.single_apply]

open Filter Topology in
theorem main {n l k : ℕ} (hl : 0 < l)
    (f : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n))) (hD : IsOpen D)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) D) (hh : ∀ j, ContDiffOn ℝ 1 (h j) D)
    (xbar : EuclideanSpace ℝ (Fin n)) (hxD : xbar ∈ D)
    (h21 : (∀ i, f i xbar = 0) ∧ ∀ j, h j xbar = 0)
    (h22 : ¬ ∃ x ∈ D, (∀ i, f i x < 0) ∧ ∀ j, h j x = 0)
    (h25 : LinearIndependent ℝ (fun j => gradient (h j) xbar)) :
    ¬ ∃ y : EuclideanSpace ℝ (Fin n),
      (∀ i, inner ℝ y (gradient (f i) xbar) < 0) ∧ ∀ j, inner ℝ y (gradient (h j) xbar) = 0 := by
  classical
  rintro ⟨y, hyf, hyh⟩
  have hnhds : D ∈ 𝓝 xbar := hD.mem_nhds hxD
  have hfs : ∀ i, HasStrictFDerivAt (f i) (fderiv ℝ (f i) xbar) xbar := fun i =>
    ((hf i).contDiffAt hnhds).hasStrictFDerivAt one_ne_zero
  have hhs : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) xbar) xbar := fun j =>
    ((hh j).contDiffAt hnhds).hasStrictFDerivAt one_ne_zero
  have hgrad : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ u xbar v = inner ℝ v (gradient u xbar) := by
    intro u v
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  let H : EuclideanSpace ℝ (Fin n) → (Fin k → ℝ) := fun x j => h j x
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun j => fderiv ℝ (h j) xbar
  have hH : HasStrictFDerivAt H L xbar := hasStrictFDerivAt_pi'.mpr hhs
  have hLv : ∀ v j, L v j = inner ℝ v (gradient (h j) xbar) := fun v j => hgrad (h j) v
  have hL : L.range = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨v, hv⟩ := dual_family (fun j => gradient (h j) xbar) h25 c
    refine ⟨v, funext fun j => ?_⟩
    show L v j = c j
    rw [hLv]; exact hv j
  have hyker : y ∈ L.ker := by
    rw [LinearMap.mem_ker]
    funext j
    show L y j = 0
    rw [hLv]; exact hyh j
  let z : L.ker := ⟨y, hyker⟩
  let φ := hH.implicitFunction H L hL
  have hH0 : H xbar = 0 := funext h21.2
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t => φ (H xbar) (t • z)
  have hc0 : c 0 = xbar := by simp [c, φ]
  have hφ := hH.to_implicitFunction hL
  have hcd : HasDerivAt c y 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const z
    have hφ' : HasFDerivAt (φ (H xbar)) L.ker.subtypeL ((0:ℝ) • z) := by
      rw [zero_smul]; exact hφ.hasFDerivAt
    have h2 := hφ'.comp_hasDerivAt (0:ℝ) h1
    exact h2
  have hcont : ContinuousAt c 0 := hcd.continuousAt
  have hev1 : ∀ᶠ t in 𝓝 (0:ℝ), H (c t) = H xbar := by
    have := hH.map_implicitFunction_eq hL
    have ht : Tendsto (fun t : ℝ => (H xbar, t • z)) (𝓝 0) (𝓝 (H xbar, 0)) := by
      have : Continuous (fun t : ℝ => (H xbar, t • z)) := by fun_prop
      simpa using this.tendsto 0
    exact ht.eventually this
  have hev2 : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ D := hcont.eventually (by rw [hc0]; exact hnhds)
  have hev3 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, f i (c t) < 0 := by
    rw [Filter.eventually_all]
    intro i
    have hd : HasDerivAt (f i ∘ c) (fderiv ℝ (f i) xbar y) 0 := by
      have hf' : HasFDerivAt (f i) (fderiv ℝ (f i) xbar) (c 0) := by
        rw [hc0]; exact (hfs i).hasFDerivAt
      exact hf'.comp_hasDerivAt (0:ℝ) hcd
    have hs := hd.tendsto_slope_zero_right
    have hneg : fderiv ℝ (f i) xbar y < 0 := by rw [hgrad]; exact hyf i
    have := hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht0 htpos
    have hpos : (0:ℝ) < t := htpos
    simp only [Function.comp, zero_add, smul_eq_mul, hc0, h21.1 i, sub_zero] at ht0
    by_contra hge
    push Not at hge
    have : 0 ≤ t⁻¹ * f i (c t) := mul_nonneg (inv_nonneg.mpr hpos.le) hge
    linarith
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hev3.and (nhdsWithin_le_nhds hev2)).and
    (nhdsWithin_le_nhds hev1)).exists
  refine h22 ⟨c t, ht2, ht1, fun j => ?_⟩
  have := congrFun ht3 j
  simp only [H] at this
  rw [this]; exact h21.2 j

end MangasarianFJ.GenFJ

theorem solution {n l k : ℕ} (hl : 0 < l)
    (f : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n))) (hD : IsOpen D)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) D) (hh : ∀ j, ContDiffOn ℝ 1 (h j) D)
    (xbar : EuclideanSpace ℝ (Fin n)) (hxD : xbar ∈ D)
    (h21 : (∀ i, f i xbar = 0) ∧ ∀ j, h j xbar = 0)
    (h22 : ¬ ∃ x ∈ D, (∀ i, f i x < 0) ∧ ∀ j, h j x = 0)
    (h25 : LinearIndependent ℝ (fun j => gradient (h j) xbar)) :
    ¬ ∃ y : EuclideanSpace ℝ (Fin n),
      (∀ i, inner ℝ y (gradient (f i) xbar) < 0) ∧ ∀ j, inner ℝ y (gradient (h j) xbar) = 0 :=
  MangasarianFJ.GenFJ.main hl f h D hD hf hh xbar hxD h21 h22 h25
