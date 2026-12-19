-- Prove2me | solution 1 for FiniteEnergyPlane.graphChart_rescaled_bounds_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T15:19:13.348024+00:00
-- url     : https://prove2.me/submissions/6b1bd91c-b293-4acf-9abc-bea3d1631081

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_c3.hex_d2.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_near_puncture



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- the linear map `(x, y) ↦ (l x, y)` -/
noncomputable def secL (l : ℝ) (hl : l ≠ 0) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl)).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

theorem secL_apply (l : ℝ) (hl : l ≠ 0) (q : ℂ × ℂ) : secL l hl q = ((l : ℂ) * q.1, q.2) := by
  ext <;> simp [secL, ContinuousLinearEquiv.smulLeft, Units.smul_def]

theorem secL_norm_le (l : ℝ) (hl : l ≠ 0) :
    ‖((secL l hl : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))‖ ≤ max 1 |l| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [ContinuousLinearEquiv.coe_coe, secL_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (le_max_right _ _) (norm_fst_le q) (norm_nonneg _) (by positivity)
  · calc ‖q.2‖ ≤ 1 * ‖q‖ := by rw [one_mul]; exact norm_snd_le q
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- derivative bounds under an affine change of the first variable -/
theorem sec_affine_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ × ℂ → F)
    (a : ℂ) (l : ℝ) (hl : l ≠ 0) (μ : ℝ) (k : ℕ) (q : ℂ × ℂ)
    (hf : ContDiffAt ℝ ∞ f (a + (l : ℂ) * q.1, q.2)) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => μ • f (a + (l : ℂ) * p.1, p.2)) q ∧
    ‖iteratedFDeriv ℝ k (fun p : ℂ × ℂ => μ • f (a + (l : ℂ) * p.1, p.2)) q‖ ≤
      |μ| * (‖iteratedFDeriv ℝ k f (a + (l : ℂ) * q.1, q.2)‖ * max 1 |l| ^ k) ∧
    ∀ v : ℂ × ℂ, fderiv ℝ (fun p : ℂ × ℂ => μ • f (a + (l : ℂ) * p.1, p.2)) q v =
      μ • fderiv ℝ f (a + (l : ℂ) * q.1, q.2) ((l : ℂ) * v.1, v.2) := by
  set L := secL l hl with hL
  set h : ℂ × ℂ → F := fun p => f ((a, 0) + p) with hh
  have hpt : ∀ p : ℂ × ℂ, (a, (0 : ℂ)) + L p = (a + (l : ℂ) * p.1, p.2) := fun p => by
    rw [hL, secL_apply]; simp
  have e1 : (fun p : ℂ × ℂ => f (a + (l : ℂ) * p.1, p.2)) = h ∘ L := by
    funext p; simp only [hh, Function.comp_apply, hpt]
  have hfh : ContDiffAt ℝ ∞ h (L q) := by
    have : ContDiffAt ℝ ∞ f ((a, (0 : ℂ)) + L q) := by rw [hpt]; exact hf
    exact this.comp (L q) (contDiffAt_const.add contDiffAt_id)
  have hc : ContDiffAt ℝ ∞ (h ∘ L) q := hfh.comp q L.contDiff.contDiffAt
  have e2 : (fun p : ℂ × ℂ => μ • f (a + (l : ℂ) * p.1, p.2)) = fun p => μ • (h ∘ L) p := by
    rw [← e1]
  have hD : HasFDerivAt f (fderiv ℝ f (a + (l : ℂ) * q.1, q.2)) (a + (l : ℂ) * q.1, q.2) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  rw [e2]
  refine ⟨contDiffAt_const.smul hc, ?_, fun v => ?_⟩
  · have hc' : ContDiffAt ℝ k (h ∘ L) q := hc.of_le (by exact_mod_cast le_top)
    have e3 : iteratedFDeriv ℝ k (fun p => μ • (h ∘ L) p) q = μ • iteratedFDeriv ℝ k (h ∘ L) q :=
      iteratedFDeriv_const_smul_apply hc'
    rw [e3, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e4 : iteratedFDeriv ℝ k (h ∘ L) q =
        (iteratedFDeriv ℝ k h (L q)).compContinuousLinearMap
          fun _ => (L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) := by
      have := L.iteratedFDerivWithin_comp_right h uniqueDiffOn_univ (x := q) (mem_univ _) k
      simpa only [preimage_univ, iteratedFDerivWithin_univ] using this
    have e5 : iteratedFDeriv ℝ k h (L q) = iteratedFDeriv ℝ k f (a + (l : ℂ) * q.1, q.2) := by
      rw [hh, iteratedFDeriv_comp_add_left, hpt]
    rw [e4, e5]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (secL_norm_le l hl) _
  · have hh' : HasFDerivAt h (fderiv ℝ f (a + (l : ℂ) * q.1, q.2)) (L q) := by
      rw [← hpt q] at hD ⊢
      have := hD.comp (L q) ((hasFDerivAt_id (𝕜 := ℝ) (L q)).const_add (a, (0 : ℂ)))
      exact this
    have h2 := (hh'.comp q L.hasFDerivAt).const_smul μ
    have h3 : fderiv ℝ (fun p => μ • (h ∘ L) p) q = _ := h2.fderiv
    rw [h3]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [hL, secL_apply]

theorem sec_finset_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ ε > 0, ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε (f a), lt_min hε (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs i hi)

theorem sec_finset_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ M ≥ 1, ∀ i ∈ s, f i ≤ M := by
  classical
  obtain ⟨M, hM⟩ := (s.image f).exists_le
  exact ⟨max 1 M, le_max_left _ _, fun i hi =>
    (hM _ (Finset.mem_image_of_mem f hi)).trans (le_max_right _ _)⟩

theorem sec_weight_zero_iff (Γ₀ : Finset ℂ) (z : ℂ) : cylWeight Γ₀ z = 0 ↔ z ∈ (Γ₀ : Set ℂ) := by
  unfold cylWeight
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, h⟩; rw [norm_eq_zero, sub_eq_zero] at h; rw [h]; exact hw
  · intro h; exact ⟨z, h, by simp⟩

theorem sec_weight_nonneg (Γ₀ : Finset ℂ) (z : ℂ) : 0 ≤ cylWeight Γ₀ z :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem sec_weight_pos (Γ₀ : Finset ℂ) {z : ℂ} (h : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  (sec_weight_nonneg _ _).lt_of_ne fun h' => h ((sec_weight_zero_iff _ _).1 h'.symm)

theorem sec_weight_cont (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight
  exact continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm

/-- the weight is Lipschitz on bounded sets -/
theorem sec_weight_lip (Γ₀ : Finset ℂ) (R : ℝ) :
    ∃ L ≥ 1, ∀ x ∈ closedBall (0 : ℂ) R, ∀ y ∈ closedBall (0 : ℂ) R,
      |cylWeight Γ₀ x - cylWeight Γ₀ y| ≤ L * ‖x - y‖ := by
  classical
  induction Γ₀ using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun x _ y _ => by simp [cylWeight]⟩
  | insert a s ha ih =>
    obtain ⟨L, hL, h⟩ := ih
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (sec_weight_cont s).continuousOn
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (f := fun z => ‖z - a‖) (by fun_prop)
    refine ⟨max 1 (max M' 0 * L + max M 0), le_max_left _ _, fun x hx y hy => ?_⟩
    have e : ∀ z, cylWeight (insert a s) z = ‖z - a‖ * cylWeight s z := fun z => by
      unfold cylWeight; rw [Finset.prod_insert ha]
    rw [e, e]
    have h1 : ‖x - a‖ * cylWeight s x - ‖y - a‖ * cylWeight s y =
      ‖x - a‖ * (cylWeight s x - cylWeight s y) + (‖x - a‖ - ‖y - a‖) * cylWeight s y := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 : |‖x - a‖ - ‖y - a‖| ≤ ‖x - y‖ := by
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_); congr 1; ring
    have h3 : |‖x - a‖| ≤ max M' 0 := by
      have := hM' x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    have h4 : |cylWeight s y| ≤ max M 0 := by
      have := hM y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    calc _ ≤ max M' 0 * (L * ‖x - y‖) + ‖x - y‖ * max M 0 :=
          add_le_add (mul_le_mul h3 (h x hx y hy) (abs_nonneg _) (le_max_right _ _))
            (mul_le_mul h2 h4 (abs_nonneg _) (norm_nonneg _))
      _ = (max M' 0 * L + max M 0) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- uniform bounds for the rescaled charts at the points `(0, b)` -/
theorem sec_bg_centre (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ δ > 0, ∃ r > 0, r ≤ c ∧
      (∀ z ∈ closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ), ∀ b ∈ ball (0 : ℂ) c,
        Φ (z, b) ≠ 0 ∧ ContDiffAt ℝ ∞ Φ (z, b)) ∧
      ∀ n : ℕ, ∃ C ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ), ∀ b ∈ ball (0 : ℂ) r,
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) v‖ := by
  obtain ⟨hc, R, hR, hsm, hbij, -, -, -⟩ := id hΦ
  choose! ε hε r hr Cn hCn using graphChart_rescaled_bounds_near_puncture H hH e ρ Γ₀ u₀ hΓ c Φ hΦ
  obtain ⟨ε₀, hε₀, hεle⟩ := sec_finset_pos Γ₀ ε hε
  obtain ⟨r₀, hr₀, hrle⟩ := sec_finset_pos Γ₀ r hr
  set δ : ℝ := (R - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδR : 1 + δ < R := by rw [hδ]; linarith
  have hOo : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  have hsub : closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ) ⊆ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left (closedBall_subset_ball hδR)
  have hbase : ∀ z ∈ closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ), ∀ b ∈ ball (0 : ℂ) c,
      Φ (z, b) ≠ 0 ∧ ContDiffAt ℝ ∞ Φ (z, b) := fun z hz b hb =>
    ⟨(hbij z (hsub hz) b hb).1, hsm.contDiffAt (hOo.mem_nhds ⟨hsub hz, hb⟩)⟩
  refine ⟨δ, hδ0, min r₀ (c / 2), by positivity, (min_le_right _ _).trans (by linarith), hbase,
    fun n => ?_⟩
  obtain ⟨C₁, hC₁, hC₁le⟩ := sec_finset_le Γ₀ (fun w => Cn w n)
  -- the compact part
  set Kc : Set ℂ := closedBall (0 : ℂ) (1 + δ) ∩ ⋂ w ∈ Γ₀, {z | ε₀ ≤ ‖z - w‖} with hKc
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
  have hKs : Kc ⊆ closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ) := by
    rintro z ⟨hz, hz2⟩
    refine ⟨hz, fun hzΓ => ?_⟩
    have := mem_iInter₂.1 hz2 z hzΓ
    simp only [mem_setOf_eq, sub_self, norm_zero] at this
    linarith
  have hQc : IsCompact (Kc ×ˢ closedBall (0 : ℂ) (c / 2)) := hKcc.prod (isCompact_closedBall _ _)
  have hQs : Kc ×ˢ closedBall (0 : ℂ) (c / 2) ⊆
      (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c := by
    rintro ⟨z, b⟩ ⟨hz, hb⟩
    exact ⟨hsub (hKs hz), closedBall_subset_ball (by linarith) hb⟩
  have hD : ∀ k : ℕ, ContinuousOn (iteratedFDeriv ℝ k Φ) (Kc ×ˢ closedBall (0 : ℂ) (c / 2)) :=
    fun k p hp => ((hsm.contDiffAt (hOo.mem_nhds (hQs hp))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  choose Mk hMk using fun k => hQc.exists_bound_of_continuousOn (hD k)
  obtain ⟨M₂, hM₂, hM₂le⟩ := sec_finset_le (Finset.range (n + 1)) Mk
  have hinv : ContinuousOn (fun p => (fderiv ℝ Φ p).inverse)
      (Kc ×ˢ closedBall (0 : ℂ) (c / 2)) := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ Φ p := hsm.contDiffAt (hOo.mem_nhds (hQs hp))
    have h2 := (hbij p.1 (hQs hp).1 p.2 (hQs hp).2).2
    set E := (LinearEquiv.ofBijective (fderiv ℝ Φ p : ℂ × ℂ →ₗ[ℝ] V 1) h2).toContinuousLinearEquiv
    have hE : (E : ℂ × ℂ →L[ℝ] V 1) = fderiv ℝ Φ p := ContinuousLinearMap.ext fun _ => rfl
    have h3 : ContinuousAt ContinuousLinearMap.inverse (fderiv ℝ Φ p) := by
      rw [← hE]; exact (contDiffAt_map_inverse (n := 0) E).continuousAt
    have h4 : ContinuousAt (fderiv ℝ Φ) p :=
      (h1.fderiv_right (m := 0) (by simp)).continuousAt
    exact (ContinuousAt.comp (g := ContinuousLinearMap.inverse) h3 h4).continuousWithinAt
  obtain ⟨M₃, hM₃⟩ := hQc.exists_bound_of_continuousOn hinv
  have hN : ContinuousOn (fun z => Φ (z, 0)) Kc := fun z hz =>
    ((hbase z (hKs hz) 0 (mem_ball_self hc)).2.continuousAt.comp
      (f := fun z : ℂ => (z, (0 : ℂ))) (by fun_prop)).continuousWithinAt
  obtain ⟨M₄, hM₄⟩ := hKcc.exists_bound_of_continuousOn hN
  obtain ⟨M₅, hM₅⟩ := hKcc.exists_bound_of_continuousOn (f := fun z => ‖Φ (z, 0)‖⁻¹)
    (hN.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hbase z (hKs hz) 0 (mem_ball_self hc)).1)
  obtain ⟨M₆, hM₆⟩ := hKcc.exists_bound_of_continuousOn (sec_weight_cont Γ₀).continuousOn
  obtain ⟨M₇, hM₇⟩ := hKcc.exists_bound_of_continuousOn (f := fun z => (cylWeight Γ₀ z)⁻¹)
    ((sec_weight_cont Γ₀).continuousOn.inv₀ fun z hz => (sec_weight_pos Γ₀ (hKs hz).2).ne')
  set A : ℝ := max 1 M₅ * (M₂ * max 1 M₆ ^ n) with hA
  set B : ℝ := max 1 M₇ * (max 0 M₃ * max 0 M₄) with hB
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨C₁ + A + B, by linarith, fun z hz b hb => ?_⟩
  have hbr : b ∈ ball (0 : ℂ) r₀ := ball_subset_ball (min_le_left _ _) hb
  have hbc : b ∈ closedBall (0 : ℂ) (c / 2) := by
    rw [mem_ball] at hb; exact (hb.le.trans (min_le_right _ _))
  by_cases hnear : ∃ w ∈ Γ₀, ‖z - w‖ < ε₀
  · obtain ⟨w, hw, hzw⟩ := hnear
    have hpos : 0 < ‖z - w‖ := by
      rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hz.2 hw
    obtain ⟨-, -, h3⟩ := hCn w hw n z hpos (hzw.trans_le (hεle w hw))
    obtain ⟨-, h4, -, h5⟩ := h3 b (ball_subset_ball (hrle w hw) hbr)
    have hle : Cn w n ≤ C₁ + A + B := by linarith [hC₁le w hw]
    exact ⟨fun k hk => (h4 k hk).trans hle, fun v => (h5 v).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  · push_neg at hnear
    have hzK : z ∈ Kc := ⟨hz.1, mem_iInter₂.2 hnear⟩
    have hp : (z, b) ∈ Kc ×ˢ closedBall (0 : ℂ) (c / 2) := ⟨hzK, hbc⟩
    have hw := sec_weight_pos Γ₀ hz.2
    have hNz : 0 < ‖Φ (z, 0)‖ := norm_pos_iff.2 (hbase z hz 0 (mem_ball_self hc)).1
    have h6 := hM₆ z hzK
    have h7 := hM₇ z hzK
    have h5 := hM₅ z hzK
    rw [Real.norm_eq_abs] at h5 h6 h7
    have hcd : ContDiffAt ℝ ∞ Φ (z + (cylWeight Γ₀ z : ℂ) * ((0 : ℂ), b).1, ((0 : ℂ), b).2) := by
      simpa using hsm.contDiffAt (hOo.mem_nhds (hQs hp))
    have key := fun k => sec_affine_iter Φ z (cylWeight Γ₀ z) hw.ne' ‖Φ (z, 0)‖⁻¹ k (0, b) hcd
    simp only [mul_zero, add_zero] at key
    constructor
    · intro k hk
      refine (key k).2.1.trans ?_
      have h1 : ‖iteratedFDeriv ℝ k Φ (z, b)‖ ≤ M₂ :=
        (hMk k _ hp).trans (hM₂le k (Finset.mem_range.2 (by omega)))
      have h2 : max 1 |cylWeight Γ₀ z| ^ k ≤ max 1 M₆ ^ n :=
        (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl h6) k).trans
          (pow_le_pow_right₀ (le_max_left _ _) hk)
      have h3 : |‖Φ (z, 0)‖⁻¹| * (‖iteratedFDeriv ℝ k Φ (z, b)‖ * max 1 |cylWeight Γ₀ z| ^ k) ≤ A := by
        rw [hA]
        exact mul_le_mul (h5.trans (le_max_right _ _))
          (mul_le_mul h1 h2 (by positivity) (by linarith)) (by positivity) (by positivity)
      linarith
    · intro v
      rw [(key 0).2.2 v]
      have h2 := (hbij z (hQs hp).1 b (hQs hp).2).2
      set y := fderiv ℝ Φ (z, b) ((cylWeight Γ₀ z : ℂ) * v.1, v.2) with hy
      have h8 : ‖(((cylWeight Γ₀ z : ℂ) * v.1, v.2) : ℂ × ℂ)‖ ≤ max 0 M₃ * ‖y‖ := by
        set E := (LinearEquiv.ofBijective
          (fderiv ℝ Φ (z, b) : ℂ × ℂ →ₗ[ℝ] V 1) h2).toContinuousLinearEquiv with hEd
        have hE : (E : ℂ × ℂ →L[ℝ] V 1) = fderiv ℝ Φ (z, b) := ContinuousLinearMap.ext fun _ => rfl
        have h9 : (fderiv ℝ Φ (z, b)).inverse y = ((cylWeight Γ₀ z : ℂ) * v.1, v.2) := by
          rw [hy, ← hE, ContinuousLinearMap.inverse_equiv]; simp
        rw [← h9]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((hM₃ _ hp).trans (le_max_right _ _)) (norm_nonneg _))
      have h9 : ‖v‖ ≤ max 1 M₇ * ‖(((cylWeight Γ₀ z : ℂ) * v.1, v.2) : ℂ × ℂ)‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have e1 : v.1 = ((cylWeight Γ₀ z)⁻¹ : ℝ) * ((cylWeight Γ₀ z : ℂ) * v.1) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hw.ne']; simp
          calc ‖v.1‖ = |(cylWeight Γ₀ z)⁻¹| * ‖(cylWeight Γ₀ z : ℂ) * v.1‖ := by
                conv_lhs => rw [e1]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ _ := mul_le_mul (h7.trans (le_max_right _ _))
                (norm_fst_le (((cylWeight Γ₀ z : ℂ) * v.1, v.2) : ℂ × ℂ)) (norm_nonneg _)
                (by positivity)
        · calc ‖v.2‖ = 1 * ‖v.2‖ := (one_mul _).symm
            _ ≤ _ := mul_le_mul (le_max_left _ _)
                (norm_snd_le (((cylWeight Γ₀ z : ℂ) * v.1, v.2) : ℂ × ℂ)) (norm_nonneg _)
                (by positivity)
      have h10 : ‖y‖ ≤ max 0 M₄ * ‖‖Φ (z, 0)‖⁻¹ • y‖ := by
        rw [norm_smul, norm_inv, norm_norm]
        have : ‖Φ (z, 0)‖ ≤ max 0 M₄ := (hM₄ z hzK).trans (le_max_right _ _)
        calc ‖y‖ = ‖Φ (z, 0)‖ * (‖Φ (z, 0)‖⁻¹ * ‖y‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ hNz.ne', one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
      have h11 : ‖v‖ ≤ B * ‖‖Φ (z, 0)‖⁻¹ • y‖ := by
        rw [hB]
        calc ‖v‖ ≤ max 1 M₇ * (max 0 M₃ * (max 0 M₄ * ‖‖Φ (z, 0)‖⁻¹ • y‖)) :=
              h9.trans (mul_le_mul_of_nonneg_left (h8.trans
                (mul_le_mul_of_nonneg_left h10 (le_max_left _ _))) (by positivity))
          _ = _ := by ring
      refine h11.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Bounded geometry of a graph chart at the scale of the weight. -/
theorem graphChart_rescaled_bounds_closedBall_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ)
    (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, r ≤ c ∧ ∀ n : ℕ, ∃ C ≥ 1, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ∀ q ∈ ball (0 : ℂ × ℂ) r,
        z + (cylWeight Γ₀ z : ℂ) * q.1 ∉ (Γ₀ : Set ℂ) ∧
        ContDiffAt ℝ ∞ Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2) ∧
        ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q‖ ≤ C) ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q v‖ := by
  obtain ⟨δ, hδ, r₁, hr₁, hr₁c, hbase, hC⟩ := sec_bg_centre H hH e ρ Γ₀ u₀ hΓ c Φ hΦ
  have hc : 0 < c := hΦ.1
  have h0c : (0 : ℂ) ∈ ball (0 : ℂ) c := mem_ball_self hc
  obtain ⟨C₁, hC₁1, hC₁⟩ := hC 1
  obtain ⟨L, hL1, hL⟩ := sec_weight_lip Γ₀ (1 + δ)
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : ℂ) (1 + δ)).exists_bound_of_continuousOn
    (sec_weight_cont Γ₀).continuousOn
  set W' := max 1 W with hW'
  have hW'1 : 1 ≤ W' := le_max_left _ _
  have hwW : ∀ z ∈ closedBall (0 : ℂ) (1 + δ), cylWeight Γ₀ z ≤ W' := fun z hz => by
    have := hW z hz; rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))
  set r : ℝ := min r₁ (min (δ / W') (min (1 / (2 * L)) (1 / (8 * C₁)))) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hrδ : r * W' ≤ δ := by
    have : r ≤ δ / W' := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hrL : r * L ≤ 1 / 2 := by
    have : r ≤ 1 / (2 * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hrC : 2 * C₁ * r ≤ 1 / 4 := by
    have : r ≤ 1 / (8 * C₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  -- comparison of weights on the small disk
  have hcmp : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ y ∈ closedBall z (r * cylWeight Γ₀ z),
      y ∈ closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ) ∧ cylWeight Γ₀ z / 2 ≤ cylWeight Γ₀ y ∧
        cylWeight Γ₀ y ≤ 2 * cylWeight Γ₀ z := by
    intro z hz y hy
    have hzδ : z ∈ closedBall (0 : ℂ) (1 + δ) := closedBall_subset_closedBall (by linarith) hz.1
    have hw := sec_weight_pos Γ₀ hz.2
    have hd : ‖y - z‖ ≤ r * cylWeight Γ₀ z := by rw [← dist_eq_norm]; exact hy
    have hyδ : y ∈ closedBall (0 : ℂ) (1 + δ) := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
      have h2 : r * cylWeight Γ₀ z ≤ r * W' := mul_le_mul_of_nonneg_left (hwW z hzδ) hr0.le
      calc ‖y‖ = ‖z + (y - z)‖ := by congr 1; ring
        _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h3 := (hL y hyδ z hzδ).trans (mul_le_mul_of_nonneg_left hd (by linarith))
    have h4 : L * (r * cylWeight Γ₀ z) ≤ cylWeight Γ₀ z / 2 := by
      have := mul_le_mul_of_nonneg_right hrL hw.le; linarith
    have h5 := abs_le.1 (h3.trans h4)
    refine ⟨⟨hyδ, fun hyΓ => ?_⟩, by linarith [h5.1], by linarith [h5.2]⟩
    have := (sec_weight_zero_iff Γ₀ y).2 hyΓ
    linarith [h5.1]
  -- derivative of the zero section
  have hder : ∀ y ∈ closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ),
      DifferentiableAt ℝ (fun y => Φ (y, 0)) y ∧
      ‖fderiv ℝ (fun y => Φ (y, 0)) y‖ * cylWeight Γ₀ y ≤ C₁ * ‖Φ (y, 0)‖ := by
    intro y hy
    obtain ⟨hne, hcd⟩ := hbase y hy 0 h0c
    have hN : 0 < ‖Φ (y, 0)‖ := norm_pos_iff.2 hne
    have hw := sec_weight_pos Γ₀ hy.2
    have hfd : HasFDerivAt (fun y => Φ (y, 0))
        ((fderiv ℝ Φ (y, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) y :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y (0 : ℂ))
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    have h1 := (hC₁ y hy 0 (mem_ball_self hr₁)).1 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := (sec_affine_iter Φ y (cylWeight Γ₀ y) hw.ne' ‖Φ (y, 0)‖⁻¹ 0 (0, 0)
      (by simpa using hcd)).2.2
    simp only [mul_zero, add_zero] at h2
    have h3 : ‖(fderiv ℝ Φ (y, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)‖ ≤
        C₁ * ‖Φ (y, 0)‖ / cylWeight Γ₀ y := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have h4 := (ContinuousLinearMap.le_opNorm _ ((x, 0) : ℂ × ℂ)).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      have e1 : (((cylWeight Γ₀ y : ℂ) * x, 0) : ℂ × ℂ) = cylWeight Γ₀ y • ((x, 0) : ℂ × ℂ) := by
        ext <;> simp
      rw [h2 (x, 0), e1, map_smul, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs,
        abs_of_pos hw] at h4
      have e2 : ‖((x, 0) : ℂ × ℂ)‖ = ‖x‖ := by simp [Prod.norm_def]
      rw [e2] at h4
      show ‖fderiv ℝ Φ (y, 0) (x, 0)‖ ≤ _
      rw [div_mul_eq_mul_div, le_div_iff₀ hw]
      rw [inv_mul_le_iff₀ hN] at h4
      linarith
    rwa [le_div_iff₀ hw] at h3
  -- comparison of norms
  have hNcmp : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ y ∈ closedBall z (r * cylWeight Γ₀ z),
      ‖Φ (z, 0)‖ ≤ 2 * ‖Φ (y, 0)‖ ∧ ‖Φ (y, 0)‖ ≤ 2 * ‖Φ (z, 0)‖ := by
    intro z hz
    have hw := sec_weight_pos Γ₀ hz.2
    have hne : (closedBall z (r * cylWeight Γ₀ z)).Nonempty :=
      ⟨z, mem_closedBall_self (by positivity)⟩
    obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_closedBall z (r * cylWeight Γ₀ z)).exists_isMaxOn hne
      (f := fun y => ‖Φ (y, 0)‖) fun y hy =>
        (hder y (hcmp z hz y hy).1).1.continuousAt.norm.continuousWithinAt
    set M := ‖Φ (y₀, 0)‖ with hM
    have hMle : ∀ y ∈ closedBall z (r * cylWeight Γ₀ z), ‖Φ (y, 0)‖ ≤ M := fun y hy => hmax hy
    have hdiff : ∀ y ∈ closedBall z (r * cylWeight Γ₀ z), ‖Φ (y, 0) - Φ (z, 0)‖ ≤ M / 4 := by
      intro y hy
      have h1 := (convex_closedBall z (r * cylWeight Γ₀ z)).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := fun y => Φ (y, 0)) (C := 2 * C₁ * M / cylWeight Γ₀ z)
        (fun x hx => (hder x (hcmp z hz x hx).1).1) (fun x hx => ?_)
        (mem_closedBall_self (by positivity)) hy
      · refine h1.trans ?_
        have hd : ‖y - z‖ ≤ r * cylWeight Γ₀ z := by rw [← dist_eq_norm]; exact hy
        calc _ ≤ 2 * C₁ * M / cylWeight Γ₀ z * (r * cylWeight Γ₀ z) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ = (2 * C₁ * r) * M := by field_simp
          _ ≤ 1 / 4 * M := mul_le_mul_of_nonneg_right hrC (norm_nonneg _)
          _ = M / 4 := by ring
      · rw [le_div_iff₀ hw]
        have h2 := (hder x (hcmp z hz x hx).1).2
        have h3 := (hcmp z hz x hx).2.1
        have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (fderiv ℝ (fun y => Φ (y, 0)) x))
        have h5 := mul_le_mul_of_nonneg_left (hMle x hx) (by linarith : (0 : ℝ) ≤ C₁)
        linarith
    intro y hy
    have h1 := hdiff y hy
    have h2 := hdiff y₀ hy₀
    have h3 := norm_sub_norm_le (Φ (y₀, 0)) (Φ (z, 0))
    have h4 := norm_sub_norm_le (Φ (y, 0)) (Φ (z, 0))
    have h5 := norm_sub_norm_le (Φ (z, 0)) (Φ (y, 0))
    rw [norm_sub_rev] at h5
    have h6 := hMle z (mem_closedBall_self (by positivity))
    have h7 := norm_nonneg (Φ (z, 0))
    constructor <;> linarith
  refine ⟨r, hr0, hrr₁.trans hr₁c, fun n => ?_⟩
  obtain ⟨Cn, hCn1, hCn⟩ := hC n
  refine ⟨2 * (Cn * 2 ^ n) + 4 * Cn, by nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := n)],
    fun z hz q hq => ?_⟩
  have hw := sec_weight_pos Γ₀ hz.2
  set w := cylWeight Γ₀ z with hwdef
  set z' : ℂ := z + (w : ℂ) * q.1 with hz'
  have hqn : ‖q‖ < r := mem_ball_zero_iff.1 hq
  have hz'm : z' ∈ closedBall z (r * w) := by
    rw [mem_closedBall, dist_eq_norm, hz', add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hw, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_fst_le q).trans hqn.le) hw.le
  obtain ⟨hz'δ, hw1, hw2⟩ := hcmp z hz z' hz'm
  obtain ⟨hN1, hN2⟩ := hNcmp z hz z' hz'm
  have hw' := sec_weight_pos Γ₀ hz'δ.2
  set w' := cylWeight Γ₀ z' with hw'def
  have hzδ : z ∈ closedBall (0 : ℂ) (1 + δ) \ (Γ₀ : Set ℂ) :=
    ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have hNz : 0 < ‖Φ (z, 0)‖ := norm_pos_iff.2 (hbase z hzδ 0 h0c).1
  have hNz' : 0 < ‖Φ (z', 0)‖ := norm_pos_iff.2 (hbase z' hz'δ 0 h0c).1
  have hq2 : q.2 ∈ ball (0 : ℂ) r₁ := mem_ball_zero_iff.2 (((norm_snd_le q).trans_lt hqn).trans_le hrr₁)
  have hΦq := (hbase z' hz'δ q.2 (ball_subset_ball hr₁c hq2)).2
  obtain ⟨hb1, hb2⟩ := hCn z' hz'δ q.2 hq2
  set f : ℂ × ℂ → V 1 := fun p => ‖Φ (z', 0)‖⁻¹ • Φ (z' + (w' : ℂ) * p.1, p.2) with hf
  set l : ℝ := w / w' with hl
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl2 : l ≤ 2 := by rw [hl, div_le_iff₀ hw']; linarith
  have hl2' : 1 / 2 ≤ l := by rw [hl, le_div_iff₀ hw']; linarith
  have hlw : (w' : ℂ) * (l : ℂ) = w := by
    rw [← Complex.ofReal_mul, hl, mul_div_cancel₀ _ hw'.ne']
  set μ : ℝ := ‖Φ (z', 0)‖ / ‖Φ (z, 0)‖ with hμ
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμ2 : μ ≤ 2 := by rw [hμ, div_le_iff₀ hNz]; exact hN2
  have hμ2' : 1 / 2 ≤ μ := by rw [hμ, le_div_iff₀ hNz]; linarith
  have hfun : (fun p : ℂ × ℂ => ‖Φ (z, 0)‖⁻¹ • Φ (z + (w : ℂ) * p.1, p.2)) =
      fun p => μ • f (-((l : ℂ) * q.1) + (l : ℂ) * p.1, p.2) := by
    funext p
    simp only [hf]
    rw [smul_smul]
    congr 1
    · rw [hμ]; field_simp
    · congr 2
      rw [hz', ← hlw]; ring
  have hfcd : ContDiffAt ℝ ∞ f (-((l : ℂ) * q.1) + (l : ℂ) * q.1, q.2) := by
    refine (sec_affine_iter Φ z' w' hw'.ne' ‖Φ (z', 0)‖⁻¹ 0 _ ?_).1
    simpa using hΦq
  have key := fun k => sec_affine_iter f (-((l : ℂ) * q.1)) l hl0.ne' μ k q hfcd
  rw [hfun]
  simp only [neg_add_cancel] at key
  refine ⟨hz'δ.2, hΦq, (key 0).1, fun k hk => (key k).2.1.trans ?_, fun v => ?_⟩
  · rw [abs_of_pos hμ0, abs_of_pos hl0]
    have h1 : max 1 l ^ k ≤ 2 ^ n :=
      (pow_le_pow_left₀ (by positivity) (max_le one_le_two hl2) k).trans
        (pow_le_pow_right₀ one_le_two hk)
    have h2 := mul_le_mul hμ2 (mul_le_mul (hb1 k hk) h1 (by positivity) (by linarith))
      (by positivity) (by norm_num)
    linarith
  · rw [(key 0).2.2 v, norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
    have h1 := hb2 ((l : ℂ) * v.1, v.2)
    have h2 : ‖v‖ ≤ 2 * ‖(((l : ℂ) * v.1, v.2) : ℂ × ℂ)‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · have h3 := norm_fst_le (((l : ℂ) * v.1, v.2) : ℂ × ℂ)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0] at h3
        nlinarith [norm_nonneg v.1]
      · have h3 := norm_snd_le (((l : ℂ) * v.1, v.2) : ℂ × ℂ)
        simp only at h3
        linarith [norm_nonneg v.2]
    set y := ‖fderiv ℝ f (0, q.2) ((l : ℂ) * v.1, v.2)‖ with hy
    have hy0 : 0 ≤ y := norm_nonneg _
    have h4 : y ≤ 2 * (μ * y) := by nlinarith
    have h5 : 0 ≤ 2 * (Cn * 2 ^ n) * (μ * y) := by positivity
    have h6 : Cn * y ≤ Cn * (2 * (μ * y)) := mul_le_mul_of_nonneg_left h4 (by linarith)
    calc ‖v‖ ≤ 2 * (Cn * y) := h2.trans (by linarith)
      _ ≤ _ := by nlinarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ)
    (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, r ≤ c ∧ ∀ n : ℕ, ∃ C ≥ 1, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ∀ q ∈ ball (0 : ℂ × ℂ) r,
        z + (cylWeight Γ₀ z : ℂ) * q.1 ∉ (Γ₀ : Set ℂ) ∧
        ContDiffAt ℝ ∞ Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2) ∧
        ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q‖ ≤ C) ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q v‖ :=
  graphChart_rescaled_bounds_closedBall_aux H hH e ρ Γ₀ u₀ hΓ c Φ hΦ
