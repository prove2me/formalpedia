-- Prove2me | solution 1 for EmbSelfTest.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:33:31.394675+00:00
-- url     : https://prove2.me/submissions/f9b659d9-8086-4952-9be8-b80ff19b61e1

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg

open EmbSelfTest

namespace P2M_e5eeb0e3

open scoped ComplexOrder

/-- A state is bounded: `‖f x‖ ≤ 4 ‖x‖`. -/
lemma state_norm_le {C : Type*} [CStarAlgebra C] (f : C →ₗ[ℂ] ℂ)
    (hf : ExactEmbezzlement.IsState f) (x : C) : ‖f x‖ ≤ 4 * ‖x‖ := by
  let _ := CStarAlgebra.spectralOrder C
  have _ := CStarAlgebra.spectralOrderedRing C
  have hpos : ∀ y : C, 0 ≤ y → ‖f y‖ ≤ ‖y‖ := by
    intro y hy
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
    have h1 : 0 ≤ f (star b * b) := hf.1 b
    have h2 : star b * b ≤ algebraMap ℝ C ‖star b * b‖ :=
      IsSelfAdjoint.le_algebraMap_norm_self (IsSelfAdjoint.star_mul_self b)
    obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h2)
    have h3 : 0 ≤ f (algebraMap ℝ C ‖star b * b‖ - star b * b) := hc ▸ hf.1 c
    have h4 : f (algebraMap ℝ C ‖star b * b‖) = ((‖star b * b‖ : ℝ) : ℂ) := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ C, Algebra.algebraMap_eq_smul_one, map_smul, hf.2]
      simp
    rw [map_sub, h4] at h3
    set z := f (star b * b)
    rw [Complex.nonneg_iff] at h1 h3
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im] at h3
    have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h1.2])
    rw [hz, Complex.norm_real, Real.norm_of_nonneg h1.1]
    linarith [h3.1]
  obtain ⟨y, hy0, hyn, hxy⟩ := CStarAlgebra.exists_sum_four_nonneg x
  have hfx : f x = ∑ i : Fin 4, f (Complex.I ^ (i : ℕ) • y i) := by
    conv_lhs => rw [hxy]
    rw [map_sum]
  rw [hfx]
  calc ‖∑ i : Fin 4, f (Complex.I ^ (i : ℕ) • y i)‖
      ≤ ∑ i : Fin 4, ‖f (Complex.I ^ (i : ℕ) • y i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
        exact (hpos _ (hy0 i)).trans (hyn i)
    _ = 4 * ‖x‖ := by simp

/-- The state space, as a subset of `C → ℂ` with the product topology. -/
def SS (C : Type*) [CStarAlgebra C] : Set (C → ℂ) :=
  {g | (∀ x y, g (x + y) = g x + g y) ∧ (∀ (c : ℂ) x, g (c • x) = c * g x) ∧
    (∀ a, 0 ≤ g (star a * a)) ∧ g 1 = 1}

lemma state_mem_SS {C : Type*} [CStarAlgebra C] (f : C →ₗ[ℂ] ℂ)
    (hf : ExactEmbezzlement.IsState f) : (⇑f : C → ℂ) ∈ SS C :=
  ⟨fun x y => map_add f x y, fun c x => by rw [map_smul, smul_eq_mul], hf.1, hf.2⟩

lemma SS_state {C : Type*} [CStarAlgebra C] (g : C → ℂ) (hg : g ∈ SS C) :
    ∃ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f ∧ ⇑f = g :=
  ⟨{ toFun := g, map_add' := hg.1, map_smul' := fun c x => by rw [hg.2.1]; rfl },
    ⟨hg.2.2.1, hg.2.2.2⟩, rfl⟩

lemma isClosed_SS (C : Type*) [CStarAlgebra C] : IsClosed (SS C) := by
  have h1 : IsClosed {g : C → ℂ | ∀ x y, g (x + y) = g x + g y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  have h2 : IsClosed {g : C → ℂ | ∀ (c : ℂ) x, g (c • x) = c * g x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have h3 : IsClosed {g : C → ℂ | ∀ a, 0 ≤ g (star a * a)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply _)
  have h4 : IsClosed {g : C → ℂ | g 1 = 1} := isClosed_eq (continuous_apply _) continuous_const
  have : SS C = {g : C → ℂ | ∀ x y, g (x + y) = g x + g y} ∩
      ({g : C → ℂ | ∀ (c : ℂ) x, g (c • x) = c * g x} ∩
        ({g : C → ℂ | ∀ a, 0 ≤ g (star a * a)} ∩ {g : C → ℂ | g 1 = 1})) := by
    ext g
    simp [SS]
  rw [this]
  exact h1.inter (h2.inter (h3.inter h4))

lemma isCompact_SS (C : Type*) [CStarAlgebra C] : IsCompact (SS C) := by
  have hsub : SS C ⊆ Set.pi Set.univ (fun x : C => Metric.closedBall (0 : ℂ) (4 * ‖x‖)) := by
    intro g hg x _
    obtain ⟨f, hf, rfl⟩ := SS_state g hg
    rw [Metric.mem_closedBall, dist_zero_right]
    exact state_norm_le f hf x
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun x => isCompact_closedBall _ _)
    (isClosed_SS C) hsub

lemma convex_SS (C : Type*) [CStarAlgebra C] : Convex ℝ (SS C) := by
  intro g1 hg1 g2 hg2 a b ha hb hab
  obtain ⟨h1a, h1s, h1p, h1o⟩ := hg1
  obtain ⟨h2a, h2s, h2p, h2o⟩ := hg2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, h1a, h2a, smul_add]
    abel
  · intro c x
    simp only [Pi.add_apply, Pi.smul_apply, h1s, h2s, Complex.real_smul]
    ring
  · intro x
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have ha' : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
    have hb' : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
    exact add_nonneg (mul_nonneg ha' (h1p x)) (mul_nonneg hb' (h2p x))
  · simp only [Pi.add_apply, Pi.smul_apply, h1o, h2o, Complex.real_smul, mul_one]
    exact_mod_cast hab

/-- The main claim: the optimal state is unique and equals `fhat`. -/
theorem main {C : Type*} [CStarAlgebra C] (F : C) (fhat : C →ₗ[ℂ] ℂ)
    (hfhat : ExactEmbezzlement.IsState fhat)
    (hpure : ∀ f : C →ₗ[ℂ] ℂ, IsPureState f → (f F).re = stateSup F → f = fhat) :
    (fhat F).re = stateSup F ∧
      ∀ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f → (f F).re = stateSup F → f = fhat := by
  set R : Set ℝ := {r : ℝ | ∃ f, ExactEmbezzlement.IsState f ∧ (f F).re = r} with hRdef
  have hsupR : stateSup F = sSup R := rfl
  have hcont : Continuous (fun g : C → ℂ => (g F).re) :=
    Complex.continuous_re.comp (continuous_apply F)
  have hR : R = (fun g : C → ℂ => (g F).re) '' SS C := by
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⇑f, state_mem_SS f hf, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨f, hf, rfl⟩ := SS_state g hg
      exact ⟨f, hf, rfl⟩
  have hRc : IsCompact R := hR ▸ (isCompact_SS C).image hcont
  have hRne : R.Nonempty := ⟨_, fhat, hfhat, rfl⟩
  have hsup_mem : stateSup F ∈ R := hsupR ▸ hRc.sSup_mem hRne
  have hle : ∀ g ∈ SS C, (g F).re ≤ stateSup F := by
    intro g hg
    rw [hsupR]
    apply le_csSup hRc.bddAbove
    rw [hR]
    exact ⟨g, hg, rfl⟩
  set O : Set (C → ℂ) := SS C ∩ {g | (g F).re = stateSup F} with hOdef
  have hOc : IsCompact O := (isCompact_SS C).inter_right (isClosed_eq hcont continuous_const)
  have hOconv : Convex ℝ O := by
    refine (convex_SS C).inter ?_
    intro g1 hg1 g2 hg2 a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hg1 hg2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul, hg1, hg2]
    rw [← add_mul, hab, one_mul]
  have hOne : O.Nonempty := by
    obtain ⟨f, hf, hfr⟩ := hsup_mem
    exact ⟨⇑f, state_mem_SS f hf, hfr⟩
  have hface : IsExtreme ℝ (SS C) O := by
    refine ⟨Set.inter_subset_left, ?_⟩
    rintro g1 hg1 g2 hg2 g ⟨hgS, hgF⟩ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at hgF
    have h1 := hle g1 hg1
    have h2 := hle g2 hg2
    have hl : stateSup F = a * stateSup F + b * stateSup F := by rw [← add_mul, hab, one_mul]
    have e1 : (g1 F).re = stateSup F := by
      by_contra hne
      have hlt : (g1 F).re < stateSup F := lt_of_le_of_ne h1 hne
      nlinarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr h2)]
    exact ⟨hg1, e1⟩
  have hext : O.extremePoints ℝ ⊆ {⇑fhat} := by
    intro g hg
    have hg' := hface.extremePoints_subset_extremePoints hg
    obtain ⟨f, hf, rfl⟩ := SS_state g hg'.1
    have hpf : IsPureState f := by
      rw [IsPureState, mem_extremePoints]
      refine ⟨hf, ?_⟩
      intro f1 hf1 f2 hf2 hseg
      obtain ⟨a, b, ha, hb, hab, hfab⟩ := hseg
      have hseg' : (⇑f : C → ℂ) ∈ openSegment ℝ (⇑f1 : C → ℂ) (⇑f2 : C → ℂ) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        rw [← hfab]
        rfl
      obtain ⟨e1, e2⟩ := (mem_extremePoints.mp hg').2 _ (state_mem_SS f1 hf1) _
        (state_mem_SS f2 hf2) hseg'
      exact ⟨DFunLike.coe_injective e1, DFunLike.coe_injective e2⟩
    have := hpure f hpf hg.1.2
    rw [this]
    rfl
  have KM := closure_convexHull_extremePoints hOc hOconv
  have hOsub : O ⊆ {⇑fhat} := by
    rw [← KM]
    calc closure (convexHull ℝ (O.extremePoints ℝ)) ⊆ closure (convexHull ℝ {⇑fhat}) :=
          closure_mono (convexHull_mono hext)
      _ = {⇑fhat} := by rw [convexHull_singleton, closure_singleton]
  obtain ⟨g0, hg0⟩ := hOne
  have hg0eq : g0 = ⇑fhat := hOsub hg0
  refine ⟨?_, ?_⟩
  · have := hg0.2
    rw [hg0eq] at this
    exact this
  · intro f hf hfF
    have : (⇑f : C → ℂ) ∈ O := ⟨state_mem_SS f hf, hfF⟩
    exact DFunLike.coe_injective (hOsub this)

end P2M_e5eeb0e3

open P2M_e5eeb0e3

universe u

theorem solution {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (C : Type u) [CStarAlgebra C] (m : X → A → C) (n : Y → B → C)
    (hC : IsPOVMMaxTensor C m n) (F : C) (hF : IsSelfAdjoint F) (fhat : C →ₗ[ℂ] ℂ)
    (hfhat : ExactEmbezzlement.IsState fhat)
    (hpure : ∀ f : C →ₗ[ℂ] ℂ, IsPureState f → (f F).re = stateSup F → f = fhat) :
    ((fhat F).re = stateSup F ∧
      ∀ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f → (f F).re = stateSup F → f = fhat) ∧
    (∀ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f → (f F).re = stateSup F →
      ∀ x y a b, f (m x a * n y b) = fhat (m x a * n y b)) ∧
    (∀ c : A → B → X → Y → ℝ, F = ∑ x, ∑ y, ∑ a, ∑ b, (c a b x y : ℂ) • (m x a * n y b) →
      ∀ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f →
        (∀ x y a b, f (m x a * n y b) = (stateCorr fhat m n a b x y : ℂ)) → f = fhat) := by
  have h1 := main F fhat hfhat hpure
  refine ⟨h1, ?_, ?_⟩
  · intro f hf hfF x y a b
    rw [h1.2 f hf hfF]
  · intro c hFc f hf hcorr
    apply h1.2 f hf
    rw [← h1.1, hFc]
    simp only [map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, hcorr,
      stateCorr, Complex.ofReal_re]
