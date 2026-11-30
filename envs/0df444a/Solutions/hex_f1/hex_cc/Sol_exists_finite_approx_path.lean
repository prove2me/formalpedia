-- Prove2me | solution 1 for exists_finite_approx_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:41.12519+00:00
-- url     : https://prove2.me/submissions/ab6178ff-5d2b-431e-9599-8b36a54e4a6d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_52.hex_f2.Thm_norm_sub_compress_le
public import Theorems.hex_e4.hex_36.Thm_exists_uniform_tail_subspace
public import Theorems.hex_a6.hex_15.Thm_compress_isSelfAdjoint
public import Theorems.hex_0d.hex_f8.Thm_continuous_compress
public import Theorems.hex_96.hex_7a.Thm_norm_le_one_of_mem_unitary
public import Theorems.hex_ed.hex_cd.Thm_norm_starProjection_le
public import Theorems.hex_53.hex_b7.Thm_exists_unitary_path
public import Theorems.hex_c8.hex_13.Thm_HasDerivWithinAt_complexCLM_comp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 1000000
theorem _root_.solution {U L : ℝ → E →L[ℂ] E} {b : ℝ} (hb : 0 ≤ b) (hU0 : U 0 = 1)
    (hUu : ∀ t ∈ Icc 0 b, U t ∈ unitary (E →L[ℂ] E))
    (hUd : ∀ t ∈ Icc 0 b, HasDerivWithinAt U (I • (U t * L t)) (Icc 0 b) t)
    (hLc : ContinuousOn L (Icc 0 b)) (hLp : ∀ t ∈ Icc 0 b, IsPosTraceClass (L t))
    (X₀ : Submodule ℂ E) [FiniteDimensional ℂ X₀] {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Submodule ℂ E) (_ : FiniteDimensional ℂ K) (V : ℝ → K →L[ℂ] K), X₀ ≤ K ∧ V 0 = 1 ∧
      (∀ t ∈ Icc 0 b, V t ∈ unitary (K →L[ℂ] K)) ∧
      (∀ t ∈ Icc 0 b, HasDerivWithinAt V (I • (V t * compress K (L t))) (Icc 0 b) t) ∧
      ∀ t ∈ Icc 0 b,
        ‖K.subtypeL ∘L V t ∘L K.orthogonalProjection + (1 - K.starProjection) - U t‖ ≤ ε := by
  obtain ⟨Λ₀, hΛ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hLc
  set Λ : ℝ := max Λ₀ 0 + 1 with hΛ
  have hΛpos : 0 < Λ := by positivity
  have hLΛ : ∀ t ∈ Icc 0 b, ‖L t‖ ≤ Λ := fun t ht =>
    (hΛ₀ t ht).trans (by linarith [le_max_left Λ₀ 0])
  set C₀ : ℝ := (Real.exp (Λ * b) - 1) / Λ with hC₀
  have hC₀nn : 0 ≤ C₀ := by
    refine div_nonneg ?_ hΛpos.le
    have := Real.add_one_le_exp (Λ * b)
    nlinarith [mul_nonneg hΛpos.le hb]
  set η : ℝ := ε / (C₀ + 1) with hη
  have hηpos : 0 < η := by positivity
  set ε' : ℝ := η ^ 2 / (4 * Λ) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨K, hKfin, hXK, htail⟩ := exists_uniform_tail_subspace hLc hLp X₀ hε'pos
  haveI := hKfin
  obtain ⟨V, hV0, hVu, hVd⟩ := exists_unitary_path (A := fun t => compress K (L t)) hb
    ((continuous_compress K).comp_continuousOn hLc)
    (fun t ht => compress_isSelfAdjoint K (hLp t ht).1.isSelfAdjoint)
  refine ⟨K, hKfin, V, hXK, hV0, hVu, hVd, ?_⟩
  set P := K.starProjection with hP
  set M : ℝ → E →L[ℂ] E := fun t => P * L t * P with hM
  have hML : ∀ t ∈ Icc 0 b, ‖M t - L t‖ ≤ η := by
    intro t ht
    have h1 := norm_sub_compress_le (hLp t ht).1 K hε'pos.le (htail t ht)
    rw [norm_sub_rev]
    refine h1.trans ?_
    calc 2 * Real.sqrt (ε' * ‖L t‖) ≤ 2 * Real.sqrt (ε' * Λ) := by
          gcongr; exact hLΛ t ht
      _ = η := by
        rw [hε', show η ^ 2 / (4 * Λ) * Λ = (η / 2) ^ 2 by field_simp; ring,
          Real.sqrt_sq (by positivity)]
        ring
  have hMn : ∀ t ∈ Icc 0 b, ‖M t‖ ≤ Λ := by
    intro t ht
    calc ‖M t‖ ≤ ‖P‖ * ‖L t‖ * ‖P‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * Λ * 1 := by
          gcongr
          · exact norm_starProjection_le K
          · exact hLΛ t ht
          · exact norm_starProjection_le K
      _ = Λ := by ring
  set Φ : (K →L[ℂ] K) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E K E K.subtypeL).comp
      ((ContinuousLinearMap.compL ℂ E K K).flip K.orthogonalProjection) with hΦ
  have hΦapp : ∀ X, Φ X = K.subtypeL ∘L X ∘L K.orthogonalProjection := fun X => rfl
  set Ũ : ℝ → E →L[ℂ] E :=
    fun t => K.subtypeL ∘L V t ∘L K.orthogonalProjection + (1 - P) with hŨ
  set h : ℝ → E →L[ℂ] E := fun t => Ũ t - U t with hh
  have hkey : ∀ t, Φ (V t * compress K (L t)) = Ũ t * M t := by
    intro t
    ext x
    simp only [hΦapp, Ũ, M, P, compress, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, Submodule.starProjection_apply,
      Submodule.orthogonalProjection_mem_subspace_eq_self, Submodule.subtypeL_apply, sub_self,
      add_zero]
  have hhd : ∀ t ∈ Icc 0 b,
      HasDerivWithinAt h (I • (h t * M t + U t * (M t - L t))) (Icc 0 b) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => Φ (V s)) (Φ (I • (V t * compress K (L t))))
        (Icc 0 b) t :=
      HasDerivWithinAt.complexCLM_comp (hVd t ht) Φ
    have h2 := (h1.add_const (1 - P)).sub (hUd t ht)
    change HasDerivWithinAt ((fun s => Φ (V s) + (1 - P)) - U) _ (Icc 0 b) t
    refine (fun {f d₁ d₂ s x} (e : d₁ = d₂) (h : HasDerivWithinAt f d₂ s x) =>
      (by subst e; exact h : HasDerivWithinAt f d₁ s x)) ?_ h2
    rw [map_smul, hkey, ← smul_sub]
    congr 1
    simp only [h]
    noncomm_ring
  have hcont : ContinuousOn h (Icc 0 b) := fun t ht => (hhd t ht).continuousWithinAt
  have hderiv : ∀ x ∈ Ico 0 b,
      HasDerivWithinAt h (I • (h x * M x + U x * (M x - L x))) (Ici x) x := fun x hx =>
    (hhd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))
  have h0 : ‖h 0‖ ≤ 0 := by
    have : h 0 = 0 := by
      simp only [h, Ũ, hV0, hU0]
      ext x
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply,
        Submodule.subtypeL_apply, ContinuousLinearMap.zero_apply, P]
      rw [Submodule.starProjection_apply]
      abel
    rw [this, norm_zero]
  have hbound : ∀ x ∈ Ico 0 b, ‖I • (h x * M x + U x * (M x - L x))‖ ≤ Λ * ‖h x‖ + η := by
    intro x hx
    have hx' := Ico_subset_Icc_self hx
    rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖h x * M x + U x * (M x - L x)‖ ≤ ‖h x‖ * ‖M x‖ + ‖U x‖ * ‖M x - L x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖h x‖ * Λ + 1 * η := by
          gcongr
          · exact hMn x hx'
          · exact norm_le_one_of_mem_unitary (hUu x hx')
          · exact hML x hx'
      _ = Λ * ‖h x‖ + η := by ring
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv h0 hbound t ht
  rw [gronwallBound_of_K_ne_0 hΛpos.ne', sub_zero] at this
  simp only [zero_mul, zero_add] at this
  show ‖h t‖ ≤ ε
  calc ‖h t‖ ≤ η / Λ * (Real.exp (Λ * t) - 1) := this
    _ ≤ η / Λ * (Real.exp (Λ * b) - 1) := by gcongr; exact ht.2
    _ = η * C₀ := by rw [hC₀]; ring
    _ ≤ ε := by
        rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
