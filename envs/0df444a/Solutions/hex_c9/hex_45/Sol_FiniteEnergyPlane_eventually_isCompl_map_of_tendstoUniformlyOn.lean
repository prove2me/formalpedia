-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_isCompl_map_of_tendstoUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T10:31:40.281851+00:00
-- url     : https://prove2.me/submissions/06f9ff01-cda1-45c3-8385-ecd8870b3ffe

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Thickening



namespace FiniteEnergyPlane

open Filter Topology

theorem eventually_isCompl_map_of_tendstoUniformlyOn_aux {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E)
    (K : Set X) (hK : IsCompact K) (A : X → E →L[ℝ] E) (Aν : ℕ → X → E →L[ℝ] E)
    (hA : ContinuousOn A K) (hinj : ∀ x ∈ K, Function.Injective (A x))
    (hcompl : ∀ x ∈ K, IsCompl L (L.map (A x : E →ₗ[ℝ] E)))
    (hconv : TendstoUniformlyOn Aν A atTop K) :
    ∀ᶠ ν in atTop, ∀ x ∈ K, IsCompl L (L.map (Aν ν x : E →ₗ[ℝ] E)) := by
  classical
  let Φ : (E →L[ℝ] E) → (L × L →L[ℝ] E) := fun B =>
    L.subtypeL.comp (ContinuousLinearMap.fst ℝ L L) +
      (B.comp L.subtypeL).comp (ContinuousLinearMap.snd ℝ L L)
  have hΦ : ∀ B p, Φ B p = (p.1 : E) + B p.2 := fun B p => rfl
  have hΦc : Continuous Φ :=
    continuous_const.add ((continuous_id.clm_comp continuous_const).clm_comp continuous_const)
  let U : Set (E →L[ℝ] E) := Φ ⁻¹' Set.range (ContinuousLinearEquiv.toContinuousLinearMap (R₁ := ℝ) (M₁ := L × L) (M₂ := E))
  have hUo : IsOpen U := ContinuousLinearEquiv.isOpen.preimage hΦc
  -- bijectivity of `Φ B` gives the complement property
  have key1 : ∀ B : E →L[ℝ] E, Function.Bijective (Φ B) →
      IsCompl L (L.map (B : E →ₗ[ℝ] E)) := by
    intro B hB
    constructor
    · rw [Submodule.disjoint_def]
      intro y hyL hyB
      obtain ⟨b, hbL, rfl⟩ := hyB
      have h1 : Φ B (⟨B b, hyL⟩, 0) = Φ B (0, ⟨b, hbL⟩) := by simp [hΦ]
      have := congrArg (fun p : L × L => (p.1 : E)) (hB.1 h1)
      simpa using this
    · rw [codisjoint_iff, eq_top_iff]
      intro e _
      obtain ⟨p, rfl⟩ := hB.2 e
      rw [hΦ]
      exact Submodule.add_mem_sup p.1.2 (Submodule.mem_map_of_mem p.2.2)
  have key2 : ∀ B : E →L[ℝ] E, Function.Injective B → IsCompl L (L.map (B : E →ₗ[ℝ] E)) →
      Function.Bijective (Φ B) := by
    intro B hBi hc
    refine ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_zero (Φ B)).2 ?_
      rintro ⟨a, b⟩ h
      rw [hΦ] at h
      have hab : (a : E) = B (-(b : E)) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left h
      have ha : (a : E) ∈ L.map (B : E →ₗ[ℝ] E) :=
        ⟨-(b : E), L.neg_mem b.2, hab.symm⟩
      have ha0 : (a : E) = 0 := Submodule.disjoint_def.1 hc.1 _ a.2 ha
      have hb0 : (b : E) = 0 := by
        apply hBi
        rw [map_zero]
        have : (a : E) + B b = 0 := h
        rw [ha0, zero_add] at this
        exact this
      ext <;> simp [ha0, hb0]
    · intro e
      have he : e ∈ L ⊔ L.map (B : E →ₗ[ℝ] E) := by
        rw [codisjoint_iff.1 hc.2]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 he
      obtain ⟨b, hb, rfl⟩ := hz
      exact ⟨(⟨y, hy⟩, ⟨b, hb⟩), by rw [hΦ]; exact hyz⟩
  have bij_of_mem : ∀ B ∈ U, Function.Bijective (Φ B) := by
    rintro B ⟨e, he⟩
    have : (Φ B : L × L → E) = ⇑e := by rw [← he]; rfl
    rw [this]; exact e.bijective
  have mem_of_bij : ∀ B, Function.Bijective (Φ B) → B ∈ U := by
    intro B hB
    refine ⟨(LinearEquiv.ofBijective (Φ B : L × L →ₗ[ℝ] E) hB).toContinuousLinearEquiv, ?_⟩
    apply ContinuousLinearMap.coe_injective
    exact LinearMap.ext fun p => rfl
  have hsub : A '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_of_bij _ (key2 _ (hinj x hx) (hcompl x hx))
  obtain ⟨δ, hδ, hth⟩ := (hK.image_of_continuousOn hA).exists_thickening_subset_open hUo hsub
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv δ hδ] with ν hν x hx
  have hmem : Aν ν x ∈ U :=
    hth (Metric.mem_thickening_iff.2 ⟨A x, ⟨x, hx, rfl⟩, by rw [dist_comm]; exact hν x hx⟩)
  exact key1 _ (bij_of_mem _ hmem)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E)
    (K : Set X) (hK : IsCompact K) (A : X → E →L[ℝ] E) (Aν : ℕ → X → E →L[ℝ] E)
    (hA : ContinuousOn A K) (hinj : ∀ x ∈ K, Function.Injective (A x))
    (hcompl : ∀ x ∈ K, IsCompl L (L.map (A x : E →ₗ[ℝ] E)))
    (hconv : TendstoUniformlyOn Aν A atTop K) :
    ∀ᶠ ν in atTop, ∀ x ∈ K, IsCompl L (L.map (Aν ν x : E →ₗ[ℝ] E)) :=
  FiniteEnergyPlane.eventually_isCompl_map_of_tendstoUniformlyOn_aux L K hK A Aν hA hinj hcompl hconv
