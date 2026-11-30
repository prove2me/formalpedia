-- Prove2me | solution 1 for phase_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:33.699218+00:00
-- url     : https://prove2.me/submissions/437c0b88-8b1c-483b-99d7-ecaec76294b9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_4a.hex_ae.Thm_abs_eigenvalues_sub_le
public import Theorems.hex_75.hex_40.Thm_exists_adapted_eigenbasis
public import Theorems.hex_6f.hex_5f.Thm_hasDerivWithinAt_eigenvalues
public import Theorems.hex_80.hex_1a.Thm_isSelfAdjoint_cayley
public import Theorems.hex_0a.hex_d5.Thm_apply_eq_of_cayley_apply
public import Theorems.hex_e4.hex_99.Thm_hasDerivWithinAt_cayley
public import Theorems.hex_6a.hex_c8.Thm_re_inner_cayley_deriv
public import Theorems.hex_10.hex_59.Thm_star_exp_neg_mul_I
public import Theorems.hex_05.hex_03.Thm_smul_mem_unitary
public import Theorems.hex_17.hex_64.Thm_continuous_cayley_comp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {n : ℕ} (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F} {s₁ s₂ β : ℝ}
    (hs : s₁ ≤ s₂)
    (hVu : ∀ t ∈ Icc s₁ s₂, V t ∈ unitary (F →L[ℂ] F))
    (hVc : ContinuousOn V (Icc s₁ s₂))
    (hVd : ∀ t ∈ Ico s₁ s₂, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico s₁ s₂, IsSelfAdjoint (A t))
    (hβ : ∀ t ∈ Icc s₁ s₂, IsUnit (1 - exp (-(β * I)) • V t)) :
    ∃ φ : Fin n → ℝ → ℝ,
      (∀ k, Continuous (φ k)) ∧
      (∀ t ∈ Icc s₁ s₂, ∃ e : OrthonormalBasis (Fin n) ℂ F,
        ∀ k, V t (e k) = exp (φ k t * I) • e k) ∧
      (∀ t ∈ Ico s₁ s₂, ∃ u : OrthonormalBasis (Fin n) ℂ F,
        ∀ k, HasDerivWithinAt (φ k) (RCLike.re ⟪u k, A t (u k)⟫_ℂ) (Ici t) t) ∧
      (∀ k t, φ k t ∈ Ioo (β - 2 * Real.pi) β) := by
  classical
  set p : ℝ → ℝ := fun t => projIcc s₁ s₂ hs t with hpdef
  have hp : ∀ t, p t ∈ Icc s₁ s₂ := fun t => Subtype.mem _
  have hpeq : ∀ t ∈ Icc s₁ s₂, p t = t := fun t ht => by simp [p, projIcc_of_mem hs ht]
  set c : ℂ := exp (-(β * I)) with hcdef
  have hc : star c * c = 1 := star_exp_neg_mul_I β
  set W : ℝ → F →L[ℂ] F := fun t => c • V (p t) with hWdef
  have hWu : ∀ t, W t ∈ unitary (F →L[ℂ] F) := fun t => smul_mem_unitary hc (hVu _ (hp t))
  have hWi : ∀ t, IsUnit (1 - W t) := fun t => hβ _ (hp t)
  have hWc : Continuous W :=
    (hVc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hp).const_smul c
  set T : ℝ → F →L[ℂ] F := fun t => cayley (W t) with hTdef
  have hT : ∀ t, (T t : F →ₗ[ℂ] F).IsSymmetric := fun t =>
    (isSelfAdjoint_cayley (hWu t) (hWi t)).isSymmetric
  have hTc : Continuous T := continuous_cayley_comp hWc hWi
  set ν : Fin n → ℝ → ℝ := fun k t => (hT t).eigenvalues hn k with hνdef
  have hνc : ∀ k, Continuous (ν k) := by
    intro k
    refine continuous_iff_continuousAt.2 fun t => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun s => ‖T s - T t‖) (𝓝 t) (𝓝 0) := by
      rw [← tendsto_iff_norm_sub_tendsto_zero]; exact hTc.continuousAt
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h0
    rw [Real.norm_eq_abs]
    exact abs_eigenvalues_sub_le (hT s) (hT t) hn k
  refine ⟨fun k t => β - Real.pi + 2 * Real.arctan (ν k t), fun k => ?_, ?_, ?_, fun k t => ?_⟩
  rotate_left 3
  · have h1 := Real.neg_pi_div_two_lt_arctan (ν k t)
    have h2 := Real.arctan_lt_pi_div_two (ν k t)
    constructor <;> linarith
  · exact continuous_const.add (continuous_const.mul (Real.continuous_arctan.comp (hνc k)))
  · intro t ht
    refine ⟨(hT t).eigenvectorBasis hn, fun k => ?_⟩
    have h1 := (hT t).apply_eigenvectorBasis hn k
    have h2 := apply_eq_of_cayley_apply (hWi t) h1
    have hV : V t = exp (β * I) • W t := by
      simp only [W, hpeq t ht, smul_smul, c, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        one_smul]
    simp only
    rw [hV, ContinuousLinearMap.smul_apply, h2, smul_smul, ← Complex.exp_add]
    congr 1
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    simp only [Algebra.algebraMap_self, RingHom.id_apply, ν]
    ring_nf
  · intro t ht
    have htI : t ∈ Icc s₁ s₂ := Ico_subset_Icc_self ht
    have hVd' : HasDerivWithinAt (fun τ => V (p τ)) (I • (V t * A t)) (Ici t) t := by
      refine (hVd t ht).congr_of_eventuallyEq ?_ (by simp only [hpeq t htI])
      filter_upwards [Icc_mem_nhdsGE ht.2] with τ hτ
      rw [hpeq τ ⟨ht.1.trans hτ.1, hτ.2⟩]
    have hWd : HasDerivWithinAt W (I • (W t * A t)) (Ici t) t := by
      have h := hVd'.const_smul c
      refine (fun {f d₁ d₂ s x} (e : d₁ = d₂) (h : HasDerivWithinAt f d₂ s x) =>
        (by subst e; exact h : HasDerivWithinAt f d₁ s x)) ?_ h
      simp only [W, hpeq t htI, smul_mul_assoc, smul_comm c I]
    have hTd := hasDerivWithinAt_cayley hWd (hWu t) (hWi t)
    set X := Ring.inverse (1 - W t)
    set D : F →L[ℂ] F := (2 : ℂ) • (star X * A t * X) with hD
    have hDs : (D : F →ₗ[ℂ] F).IsSymmetric := by
      have h1 : IsSelfAdjoint (star X * A t * X) := (hAs t ht).conjugate' X
      have : IsSelfAdjoint D := by
        rw [hD, two_smul]; exact h1.add h1
      exact this.isSymmetric
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_adapted_eigenbasis (hT t) hn hDs
    refine ⟨u, fun k => ?_⟩
    have hνd := hasDerivWithinAt_eigenvalues hT hTd hn u hu1 hu2 hu3 k
    have harc := (((Real.hasDerivAt_arctan (ν k t)).comp_hasDerivWithinAt t hνd).const_mul
      2).const_add (β - Real.pi)
    refine (fun {f₁ f₂ d₁ d₂ s x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivWithinAt f₂ d₂ s x) =>
      (by subst ef; subst ed; exact h : HasDerivWithinAt f₁ d₁ s x)) ?_ ?_ harc
    · funext x
      rfl
    · have := re_inner_cayley_deriv (hWi t) (A t) (hu1 k)
      rw [← this]
      simp only [ν]
      ring
