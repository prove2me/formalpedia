-- Prove2me | solution 1 for lower_eigenvalues_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:41.973018+00:00
-- url     : https://prove2.me/submissions/38c29063-ae81-435d-af27-634e67c2d8d1

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b5.hex_ff.Thm_kyFan_le_posTrace
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_86.hex_38.Thm_IsAdmissiblePath_continuousOn_generator
public import Theorems.hex_7d.hex_c5.Thm_exists_finite_approx_path_gen
public import Theorems.hex_07.hex_b0.Thm_norm_isometry_apply
public import Theorems.hex_8b.hex_1d.Thm_inner_compress_gen
public import Theorems.hex_60.hex_79.Thm_compress_gen_isSelfAdjoint
public import Theorems.hex_96.hex_be.Thm_kyFan_compress_gen_le
public import Theorems.hex_c2.hex_b2.Thm_lower_phases_finiteDim

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {t : ℝ} (ht : t ∈ Icc 0 b) {p : ℕ} (u : Fin p → E) (hu : Orthonormal ℂ u)
    (θ : Fin p → ℝ) (hθ : ∀ j, θ j ∈ Ioo Real.pi (2 * Real.pi))
    (heig : ∀ j, U t (u j) = exp (θ j * I) • u j) :
    ENNReal.ofReal (Real.pi * p) ≤ ∫⁻ s in Icc 0 b, posTrace (generator U b s) := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp
  set L := generator U b with hLdef
  have hb0 : 0 ≤ b := hU.pos.le
  have hsin : ∀ j, Real.sin (θ j) < 0 := fun j => by
    have := Real.sin_pos_of_pos_of_lt_pi (x := θ j - Real.pi) (by linarith [(hθ j).1])
      (by linarith [(hθ j).2])
    rw [Real.sin_sub_pi] at this
    linarith
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp0⟩, Finset.mem_univ _⟩
  set κ := Finset.univ.inf' hne (fun j => -Real.sin (θ j)) with hκdef
  have hκ : 0 < κ := (Finset.lt_inf'_iff hne).2 fun j _ => by linarith [hsin j]
  have hκle : ∀ j, κ ≤ -Real.sin (θ j) := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  set X₀ : Submodule ℂ E := Submodule.span ℂ (Set.range u) with hX₀
  haveI : FiniteDimensional ℂ X₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  obtain ⟨F, _, _, _, ι, π, V, hadj, hπι, hX, hV0, hVu, hVd, hcl⟩ :=
    exists_finite_approx_path_gen hb0 hU.start hU.unitary hU.hasDerivWithinAt
      hU.continuousOn_generator hU.posTraceClass X₀ (half_pos hκ)
  have hιu : ∀ j, ι (π (u j)) = u j := fun j => hX _ (Submodule.subset_span ⟨j, rfl⟩)
  have hinnι : ∀ x y : F, ⟪ι x, ι y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by rw [hadj, hπι]
  have hon : Orthonormal ℂ (fun j => π (u j)) := by
    rw [orthonormal_iff_ite] at hu ⊢
    intro i j
    rw [← hinnι, hιu, hιu, hu i j]
  set Y : Submodule ℂ F := Submodule.span ℂ (Set.range fun j => π (u j)) with hY
  have hYrank : finrank ℂ Y = p := by
    rw [hY, finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
  -- the quadratic form `Im ⟨y, V(t) y⟩` is negative on `Y`
  have hYneg : ∀ y ∈ Y, y ≠ 0 → (⟪y, V t y⟫_ℂ).im < 0 := by
    intro y hy hy0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
    set y := ∑ j, c j • π (u j) with hydef
    have hιy : ι y = ∑ j, c j • u j := by
      simp only [hydef, map_sum, map_smul, hιu]
    set Ũ := ι ∘L V t ∘L π + (1 - ι ∘L π) with hŨ
    have key1 : ⟪y, V t y⟫_ℂ = ⟪ι y, Ũ (ι y)⟫_ℂ := by
      simp only [hŨ, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hπι, sub_self, add_zero,
        hinnι]
    have key2 : (⟪ι y, Ũ (ι y)⟫_ℂ).im ≤ (⟪ι y, U t (ι y)⟫_ℂ).im + κ / 2 * ‖y‖ ^ 2 := by
      have h1 : ⟪ι y, Ũ (ι y)⟫_ℂ = ⟪ι y, U t (ι y)⟫_ℂ + ⟪ι y, (Ũ - U t) (ι y)⟫_ℂ := by
        rw [ContinuousLinearMap.sub_apply, inner_sub_right]; ring
      have h2 : (⟪ι y, (Ũ - U t) (ι y)⟫_ℂ).im ≤ κ / 2 * ‖y‖ ^ 2 := by
        have hny : ‖ι y‖ = ‖y‖ := norm_isometry_apply hadj hπι y
        calc (⟪ι y, (Ũ - U t) (ι y)⟫_ℂ).im ≤ ‖⟪ι y, (Ũ - U t) (ι y)⟫_ℂ‖ :=
              Complex.im_le_norm _
          _ ≤ ‖ι y‖ * ‖(Ũ - U t) (ι y)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ι y‖ * (‖Ũ - U t‖ * ‖ι y‖) := by
              gcongr; exact (Ũ - U t).le_opNorm _
          _ ≤ ‖ι y‖ * (κ / 2 * ‖ι y‖) := by
              gcongr; exact hcl t ht
          _ = κ / 2 * ‖y‖ ^ 2 := by rw [hny]; ring
      rw [h1, Complex.add_im]
      linarith
    have key3 : (⟪ι y, U t (ι y)⟫_ℂ).im ≤ -κ * ‖y‖ ^ 2 := by
      have hUx : U t (ι y) = ∑ j, (c j * exp (θ j * I)) • u j := by
        rw [hιy, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, heig, smul_smul]
      have hny : ‖y‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
        rw [← norm_isometry_apply hadj hπι y, hιy, @norm_sq_eq_re_inner ℂ, hu.inner_sum, RCLike.re_to_complex,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.conj_mul']
        norm_cast
      rw [hUx, hιy, hu.inner_sum, Complex.im_sum, hny, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have : (starRingEnd ℂ) (c j) * (c j * exp (θ j * I)) =
          exp (θ j * I) * ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← mul_assoc, Complex.conj_mul']
        push_cast
        ring
      rw [this, Complex.im_mul_ofReal, exp_ofReal_mul_I_im]
      have := hκle j
      nlinarith [sq_nonneg ‖c j‖]
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
    rw [key1]
    nlinarith [sq_pos_of_pos hy']
  -- the finite-dimensional estimate on `[0, t]`
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hVc : ContinuousOn V (Icc 0 t) := fun s hs => ((hVd s (hsub hs)).continuousWithinAt).mono hsub
  have hVd' : ∀ s ∈ Ico 0 t, HasDerivWithinAt V (I • (V s * (π ∘L L s ∘L ι))) (Ici s) s :=
    fun s hs => (hVd s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE (lt_of_lt_of_le hs.2 ht.2)) (Icc_subset_Icc_left hs.1))
  have hAs : ∀ s ∈ Ico 0 t, IsSelfAdjoint (π ∘L L s ∘L ι) := fun s hs =>
    compress_gen_isSelfAdjoint hadj (hU.posTraceClass s (hsub (Ico_subset_Icc_self hs))).1.isSelfAdjoint
  have hΦ : Continuous fun A : E →L[ℂ] E => π ∘L A ∘L ι := by fun_prop
  have hAc : ContinuousOn (fun s => π ∘L L s ∘L ι) (Icc 0 t) :=
    hΦ.comp_continuousOn (hU.continuousOn_generator.mono hsub)
  have hApos : ∀ s ∈ Icc 0 t, ∀ x, 0 ≤ RCLike.re ⟪x, (π ∘L L s ∘L ι) x⟫_ℂ := fun s hs x => by
    rw [inner_compress_gen hadj]
    exact (hU.posTraceClass s (hsub hs)).1.re_inner_nonneg_right _
  have hfd := lower_phases_finiteDim ht.1 (fun s hs => hVu s (hsub hs)) hV0 hVc hVd' hAs hAc
    hApos Y hYneg hYrank.ge
  calc ENNReal.ofReal (Real.pi * p) ≤ ∫⁻ s in Icc 0 t, kyFan p (π ∘L L s ∘L ι) := hfd
    _ ≤ ∫⁻ s in Icc 0 t, posTrace (L s) := lintegral_mono fun s =>
        (kyFan_compress_gen_le hadj hπι p _).trans (kyFan_le_posTrace p _)
    _ ≤ ∫⁻ s in Icc 0 b, posTrace (L s) := lintegral_mono_set hsub
