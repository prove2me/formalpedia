-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:01:24.161718+00:00
-- url     : https://prove2.me/submissions/3719f73c-5a53-4143-9f4c-fc1b8083fae5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_c3.hex_f4.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le
import Theorems.hex_e2.hex_66.Thm_FiniteEnergyPlane_exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le
import Theorems.hex_cd.hex_41.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_0b.hex_7f.Thm_FiniteEnergyPlane_exists_halfDisk_coordinate_of_mem_sphere
import Theorems.hex_d8.hex_49.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_comp
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_81.hex_88.Thm_DbarRegularity_exists_bound_iteratedFDerivWithin_of_isCompact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Convex



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 4000000 in
theorem exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1 ∩ U))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ U) (u k))
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ U, u k z ∈ e '' K)
    (himg : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K')
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (u k) (closedBall 0 1) z‖ ≤ M := by
  obtain ⟨hJac, -, haC, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have htop : ∀ a : ℕ, ((a : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun a => by
    exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)
  set s : Set ℂ := closedBall 0 1 with hs_def
  ------------------------------------------------------------------ images and first derivatives
  have hD : ∀ Q' : Set ℂ, IsCompact Q' → Q' ⊆ closedBall 0 1 ∩ U →
      ∃ K' : Set (V 1), IsCompact K' ∧ K' ⊆ {y | y ≠ 0} ∧ (∀ k, ∀ z ∈ Q', u k z ∈ K') ∧
        ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ k, ∀ z ∈ Q' ∩ ball (0 : ℂ) 1, ‖fderiv ℝ (u k) z‖ ≤ C₁ := by
    intro Q' hQ'c hQ'
    obtain ⟨K', hK'c, hK'0, hK'⟩ := himg Q' hQ'c hQ'
    have hK'0' : K' ⊆ {y | y ≠ 0} := fun y hy (h : y = 0) => hK'0 (h ▸ hy)
    obtain ⟨A, hA⟩ := hK'c.exists_bound_of_continuousOn (haC.continuousOn.mono hK'0')
    obtain ⟨Mg, hMg⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ A
    obtain ⟨C, hC⟩ := hgrad Q' hQ'c hQ'
    refine ⟨K', hK'c, hK'0', hK', |Mg| * |C|, by positivity, fun k z hz => ?_⟩
    have hdiff : DifferentiableAt ℝ (u k) z := (hhol k z ⟨hz.2, (hQ' hz.1).2⟩).1
    have hK : u k z ∈ K' := hK' k z hz.1
    refine (hMg (u k) z hdiff (hK'0' hK) (by simpa using hA _ hK)).trans ?_
    have hgn : 0 ≤ gradNorm H (u k) z := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc Mg * gradNorm H (u k) z ≤ |Mg| * gradNorm H (u k) z :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hgn
      _ ≤ |Mg| * |C| := mul_le_mul_of_nonneg_left ((hC k z hz).trans (le_abs_self C))
          (abs_nonneg _)
  ------------------------------------------------------------------ contradiction setup
  intro Q hQc hQ m
  by_contra hcon
  push_neg at hcon
  have hfr : ∀ n : ℕ, ∃ᶠ k in atTop, ∃ z ∈ Q, (n : ℝ) < ‖iteratedFDerivWithin ℝ m (u k) s z‖ := by
    intro n
    refine (hcon n).mono fun k hk => ?_
    simpa using hk
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently hfr
  choose z hzQ hz using hφP
  obtain ⟨zs, hzsQ, ψ₁, hψ₁, hlim⟩ := hQc.tendsto_subseq hzQ
  have hφψ : StrictMono (φ ∘ ψ₁) := hφ.comp hψ₁
  have key : ∀ (ψ₂ : ℕ → ℕ), StrictMono ψ₂ → ∀ δ > 0, ∀ M : ℝ,
      (∀ᶠ j in atTop, ∀ w ∈ s, ‖w - zs‖ < δ →
        ‖iteratedFDerivWithin ℝ m (u (φ (ψ₁ (ψ₂ j)))) s w‖ ≤ M) → False := by
    intro ψ₂ hψ₂ δ hδ M hM
    have hlim2 : Tendsto (fun j => z (ψ₁ (ψ₂ j))) atTop (𝓝 zs) :=
      hlim.comp hψ₂.tendsto_atTop
    have hnear : ∀ᶠ j in atTop, ‖z (ψ₁ (ψ₂ j)) - zs‖ < δ := by
      have := (Metric.tendsto_nhds.1 hlim2) δ hδ
      simpa [dist_eq_norm] using this
    have hbig : ∀ᶠ j : ℕ in atTop, M < (j : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt M
      filter_upwards [eventually_ge_atTop N] with j hj
      exact hN.trans_le (by exact_mod_cast hj)
    obtain ⟨j, hj1, hj2, hj3⟩ := (hM.and (hnear.and hbig)).exists
    have hle : (j : ℝ) ≤ (ψ₁ (ψ₂ j) : ℝ) := by
      exact_mod_cast (hψ₂.id_le j).trans (hψ₁.id_le _)
    have h1 := hj1 _ (hQ (hzQ _)).1 hj2
    have h2 := hz (ψ₁ (ψ₂ j))
    linarith
  have hzsD : ‖zs‖ ≤ 1 := by
    have := (hQ hzsQ).1
    rwa [mem_closedBall, dist_zero_right] at this
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hU zs (hQ hzsQ).2
  rcases hzsD.lt_or_eq with hlt | heq
  · ------------------------------------------------------------------
    -- interior point
    ------------------------------------------------------------------
    set r : ℝ := min (r₀ / 2) ((1 - ‖zs‖) / 2) with hr_def
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    have hcb : closedBall zs r ⊆ ball 0 1 ∩ U := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      refine ⟨?_, hr₀U ?_⟩
      · rw [mem_ball, dist_zero_right]
        have h1 : ‖w‖ ≤ ‖w - zs‖ + ‖zs‖ := by
          have := norm_add_le (w - zs) zs; simpa using this
        have h2 : r ≤ (1 - ‖zs‖) / 2 := min_le_right _ _
        linarith
      · rw [mem_ball, dist_eq_norm]
        have h2 : r ≤ r₀ / 2 := min_le_left _ _
        linarith
    have hcb' : closedBall zs r ⊆ closedBall 0 1 ∩ U := fun w hw =>
      ⟨ball_subset_closedBall (hcb hw).1, (hcb hw).2⟩
    obtain ⟨K', hK'c, hK'0, hK', C₁, -, hC₁⟩ := hD _ (isCompact_closedBall zs r) hcb'
    have hbb : ball zs r ⊆ closedBall zs r := ball_subset_closedBall
    obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le H hH J hJ u zs r hr K'
      hK'c hK'0 C₁
      (Eventually.of_forall fun k => (hu k).mono fun w hw => hcb' (hbb hw))
      (Eventually.of_forall fun k w hw => hhol k w (hcb (hbb hw)))
      (Eventually.of_forall fun k w hw => hK' k w (hbb hw))
      (Eventually.of_forall fun k w hw => hC₁ k w ⟨hbb hw, (hcb (hbb hw)).1⟩) m
    refine key id strictMono_id (r / 4) (by positivity) M ?_
    filter_upwards [hφψ.tendsto_atTop.eventually hM] with j hj w _ hw
    have hwb : w ∈ ball zs (r / 4) := by rw [mem_ball, dist_eq_norm]; exact hw
    have hwb' : w ∈ ball zs r := ball_subset_ball (by linarith) hwb
    have hsub : ball zs r ⊆ s := fun y hy => ball_subset_closedBall (hcb (hbb hy)).1
    have h := hj w hwb
    show ‖iteratedFDerivWithin ℝ m (u (φ (ψ₁ j))) s w‖ ≤ M
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hwb', Set.inter_eq_right.2 hsub,
      iteratedFDerivWithin_of_isOpen m isOpen_ball hwb']
    exact h
  · ------------------------------------------------------------------
    -- point of the unit circle
    ------------------------------------------------------------------
    have hzsS : zs ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere, dist_zero_right]; exact heq
    obtain ⟨g, h, Cg, r, hr, hgs, hg, hgi, hgb, hhs, hgh⟩ :=
      exists_halfDisk_coordinate_of_mem_sphere zs hzsS r₀ hr₀
    set Hq : Set ℂ := closedBall (0 : ℂ) (3 / 4) ∩ {w : ℂ | 0 ≤ w.im} with hHq
    have hHqc : IsCompact Hq :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hHqH : Hq ⊆ {w : ℂ | ‖w‖ < 1 ∧ 0 ≤ w.im} := fun w hw => by
      have := hw.1
      rw [mem_closedBall, dist_zero_right] at this
      exact ⟨by linarith, hw.2⟩
    have hgU : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ w.im → g w ∈ closedBall 0 1 ∩ U := fun w h1 h2 =>
      ⟨(hg w h1 h2).2.2.1, hr₀U (by rw [mem_ball, dist_eq_norm]; exact (hg w h1 h2).2.2.2)⟩
    set Q' : Set ℂ := g '' Hq with hQ'
    have hQ'c : IsCompact Q' := hHqc.image_of_continuousOn (hgs.continuousOn.mono hHqH)
    have hQ'D : Q' ⊆ closedBall 0 1 ∩ U := by
      rintro _ ⟨w, hw, rfl⟩
      exact hgU w (hHqH hw).1 (hHqH hw).2
    obtain ⟨K', hK'c, hK'0, hK', C₁, hC₁0, hC₁⟩ := hD Q' hQ'c hQ'D
    -- the preimage of `zs` is real
    have hzs0 : ‖zs - zs‖ < r := by simpa using hr
    obtain ⟨hhz1, hhz2, hhz3⟩ := hgh zs (sphere_subset_closedBall hzsS) hzs0
    have hhzim : (h zs).im = 0 := by
      rcases hhz2.lt_or_eq with hpos | h0
      · exfalso
        have := hgi (h zs) (by linarith) hpos
        rw [hhz3, mem_ball, dist_zero_right] at this
        linarith
      · exact h0.symm
    set x₀ : ℝ := 8 * (h zs).re with hx₀
    have hx₀le : |x₀| ≤ 4 := by
      rw [hx₀, abs_mul]
      have := (Complex.abs_re_le_norm (h zs)).trans hhz1
      norm_num; linarith
    have hhzx : (8 : ℝ) • h zs = (x₀ : ℂ) := by
      apply Complex.ext <;> simp [hx₀, hhzim]
    -- the rescaled half-disk lies in `Hq`
    have hdom : ∀ σ : ℂ, 0 ≤ σ.im → ‖σ - x₀‖ < 2 → (1 / 8 : ℝ) • σ ∈ Hq := by
      intro σ hσ hσn
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have h1 : ‖σ‖ ≤ ‖σ - x₀‖ + ‖(x₀ : ℂ)‖ := by
          have := norm_add_le (σ - x₀) (x₀ : ℂ); simpa using this
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        nlinarith
      · show 0 ≤ ((1 / 8 : ℝ) • σ).im
        rw [Complex.smul_im]; positivity
    have hsc : ContDiff ℝ ∞ (fun σ : ℂ => (1 / 8 : ℝ) • σ) := by fun_prop
    set vv : ℕ → ℂ → V 1 := fun j σ => u (φ (ψ₁ j)) (g ((1 / 8 : ℝ) • σ)) with hvv
    have hL : ‖(1 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
      refine (norm_smul_le (1 / 8 : ℝ) (ContinuousLinearMap.id ℝ ℂ)).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
      linarith
    obtain ⟨ψ₂, hψ₂, δ, hδ, hbd⟩ :=
      exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le H hH J hJ e ρ he K hK
        hKρ hK₀ vv x₀ K' hK'c hK'0 (C₁ * |Cg|)
        (Eventually.of_forall fun j => (hu _).comp ((hgs.comp hsc.contDiffOn
            fun σ hσ => hHqH (hdom σ hσ.1 hσ.2)))
          fun σ hσ => hgU _ (hHqH (hdom σ hσ.1 hσ.2)).1 (hHqH (hdom σ hσ.1 hσ.2)).2)
        (Eventually.of_forall fun j => isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J)
          (Q' ∩ ball 0 1) _ (u (φ (ψ₁ j))) (fun z hz => hhol _ z ⟨hz.2, (hQ'D hz.1).2⟩)
          (fun z hz => hJac.2.2 _ (hK'0 (hK' _ _ hz.1))) (fun σ => g ((1 / 8 : ℝ) • σ))
          fun σ hσ => by
            have hw := hHqH (hdom σ hσ.1.le hσ.2)
            have hpos : 0 < ((1 / 8 : ℝ) • σ).im := by
              rw [Complex.smul_im]; have := hσ.1; positivity
            have hdc : DifferentiableAt ℂ (fun σ : ℂ => (1 / 8 : ℝ) • σ) σ :=
              by fun_prop
            exact ⟨((hg _ hw.1 hw.2).1).comp σ hdc, ⟨_, hdom σ hσ.1.le hσ.2, rfl⟩,
              hgi _ hw.1 hpos⟩)
        (Eventually.of_forall fun j x hx => by
          have hx' : ‖(x : ℂ) - x₀‖ < 2 := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx
          have hw := hHqH (hdom (x : ℂ) (by simp) hx')
          have him : ((1 / 8 : ℝ) • (x : ℂ)).im = 0 := by simp
          exact hb _ _ ⟨hgb _ hw.1 him, (hgU _ hw.1 hw.2).2⟩)
        (Eventually.of_forall fun j σ hσ => hK' _ _ ⟨_, hdom σ hσ.1 hσ.2, rfl⟩)
        (Eventually.of_forall fun j σ hσ hσn => by
          have hwq := hdom σ hσ.le hσn
          have hw := hHqH hwq
          have hpos : 0 < ((1 / 8 : ℝ) • σ).im := by
            rw [Complex.smul_im]; positivity
          have hgw := hg _ hw.1 hw.2
          have hgi' := hgi _ hw.1 hpos
          have d0 : HasFDerivAt (fun σ : ℂ => (1 / 8 : ℝ) • σ)
              ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℂ) σ :=
            (hasFDerivAt_id σ).const_smul (1 / 8 : ℝ)
          have d1 : HasFDerivAt g (fderiv ℝ g ((1 / 8 : ℝ) • σ)) ((1 / 8 : ℝ) • σ) :=
            (hgw.1.restrictScalars ℝ).hasFDerivAt
          have d2 : HasFDerivAt (u (φ (ψ₁ j))) (fderiv ℝ (u (φ (ψ₁ j))) (g ((1 / 8 : ℝ) • σ)))
              (g ((1 / 8 : ℝ) • σ)) :=
            (hhol _ _ ⟨hgi', (hgU _ hw.1 hw.2).2⟩).1.hasFDerivAt
          have d4 : HasFDerivAt (vv j) _ σ := d2.comp σ (d1.comp σ d0)
          rw [d4.fderiv]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hC₁ _ _ ⟨⟨_, hwq, rfl⟩, hgi'⟩) ?_ (norm_nonneg _) hC₁0)
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          calc ‖fderiv ℝ g ((1 / 8 : ℝ) • σ)‖ * ‖(1 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℂ‖
              ≤ |Cg| * 1 := mul_le_mul (hgw.2.1.trans (le_abs_self _)) hL (norm_nonneg _)
                (abs_nonneg _)
            _ = |Cg| := mul_one _)
    -- uniform bounds on the half-ball, for all orders `≤ m`
    choose Mv hMv using hbd
    set Mv' : ℝ := ∑ i ∈ Finset.range (m + 1), |Mv i| with hMv'
    have hall : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (m + 1), ∀ σ : ℂ, 0 ≤ σ.im → ‖σ - x₀‖ < δ →
        ‖iteratedFDerivWithin ℝ i (vv (ψ₂ j)) {z : ℂ | 0 ≤ z.im} σ‖ ≤ Mv i :=
      (Filter.eventually_all_finset _).2 fun i _ => hMv i
    set δ₁ : ℝ := min δ 2 with hδ₁
    have hδ₁0 : 0 < δ₁ := lt_min hδ two_pos
    set t : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) δ₁ with ht
    have htd : ∀ σ ∈ t, 0 ≤ σ.im ∧ ‖σ - x₀‖ < δ ∧ ‖σ - x₀‖ < 2 := by
      intro σ hσ
      have h2 : ‖σ - x₀‖ < δ₁ := by
        have := hσ.2; rwa [mem_ball, dist_eq_norm] at this
      exact ⟨hσ.1, lt_of_lt_of_le h2 (min_le_left _ _), lt_of_lt_of_le h2 (min_le_right _ _)⟩
    have htu : UniqueDiffOn ℝ t := by
      refine (uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ?_).inter isOpen_ball
      exact ⟨Complex.I, mem_interior.2 ⟨{z : ℂ | 0 < z.im},
        fun z (hz : 0 < z.im) => (show 0 ≤ z.im from hz.le),
        isOpen_lt continuous_const Complex.continuous_im, by simp⟩⟩
    have hvvt : ∀ j, ContDiffOn ℝ ∞ (vv j) t := fun j =>
      (hu _).comp ((hgs.comp hsc.contDiffOn
          fun σ hσ => hHqH (hdom σ (htd σ hσ).1 (htd σ hσ).2.2)))
        fun σ hσ => hgU _ (hHqH (hdom σ (htd σ hσ).1 (htd σ hσ).2.2)).1
          (hHqH (hdom σ (htd σ hσ).1 (htd σ hσ).2.2)).2
    -- the coordinate map back to the half-plane
    set f : ℂ → ℂ := fun y => (8 : ℝ) • h y with hfdef
    have hfs : ContDiffOn ℝ ∞ f (ball zs (2 * r)) := hhs.const_smul (8 : ℝ)
    have hzsb : zs ∈ ball zs (2 * r) := mem_ball_self (by linarith)
    have hfc : ContinuousAt f zs := hfs.continuousOn.continuousAt (isOpen_ball.mem_nhds hzsb)
    obtain ⟨r', hr', hr'f⟩ := Metric.continuousAt_iff.1 hfc δ₁ hδ₁0
    set r₂ : ℝ := min r' r with hr₂
    have hr₂0 : 0 < r₂ := lt_min hr' hr
    set s' : Set ℂ := s ∩ ball zs r₂ with hs'
    have hs'sub : s' ⊆ ball zs (2 * r) := fun y hy =>
      ball_subset_ball (by linarith [min_le_right r' r]) hy.2
    have hs'r : ∀ y ∈ s', ‖y - zs‖ < r := fun y hy => by
      have := hy.2; rw [mem_ball, dist_eq_norm] at this
      exact lt_of_lt_of_le this (min_le_right _ _)
    have hsu' : UniqueDiffOn ℝ s' := by
      refine (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_).inter isOpen_ball
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩
    have hfm : Set.MapsTo f s' t := by
      intro y hy
      have hgy := hgh y hy.1 (hs'r y hy)
      refine ⟨?_, ?_⟩
      · show 0 ≤ ((8 : ℝ) • h y).im
        rw [Complex.smul_im, smul_eq_mul]; exact mul_nonneg (by norm_num) hgy.2.1
      · have hd : dist y zs < r' := by
          have := hy.2; rw [mem_ball] at this
          exact lt_of_lt_of_le this (min_le_left _ _)
        have := hr'f hd
        rw [mem_ball]
        have hfz : f zs = (x₀ : ℂ) := hhzx
        rwa [hfz] at this
    obtain ⟨Mf, hMf⟩ := DbarRegularity.exists_bound_iteratedFDerivWithin_of_isCompact
      (ball zs (2 * r)) isOpen_ball.uniqueDiffOn m f (hfs.of_le (htop m)) (closedBall zs r)
      (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith))
    have hMf' : ∀ y ∈ s', ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f s' y‖ ≤ Mf := by
      intro y hy i hi
      have hyb : y ∈ ball zs (2 * r) := hs'sub hy
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hsu'
        ((hfs.contDiffAt (isOpen_ball.mem_nhds hyb)).of_le (htop i)) hy,
        ← iteratedFDerivWithin_of_isOpen i isOpen_ball hyb]
      refine hMf y ?_ i hi
      rw [mem_closedBall, dist_eq_norm]; exact (hs'r y hy).le
    obtain ⟨M, hM⟩ := exists_bound_iteratedFDerivWithin_comp (X := ℂ) (Y := ℂ) (Z := V 1) m Mv' Mf
    refine key ψ₂ hψ₂ r₂ hr₂0 M ?_
    filter_upwards [hall] with j hj w hws hw
    have hws' : w ∈ s' := ⟨hws, by rw [mem_ball, dist_eq_norm]; exact hw⟩
    have heqo : Set.EqOn (u (φ (ψ₁ (ψ₂ j)))) (fun y => vv (ψ₂ j) (f y)) s' := by
      intro y hy
      have hgy := hgh y hy.1 (hs'r y hy)
      show u (φ (ψ₁ (ψ₂ j))) y = u (φ (ψ₁ (ψ₂ j))) (g ((1 / 8 : ℝ) • ((8 : ℝ) • h y)))
      rw [smul_smul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, one_smul, hgy.2.2]
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hws'.2, iteratedFDerivWithin_congr heqo hws']
    refine hM (vv (ψ₂ j)) f s' t hsu' htu ((hvvt _).of_le (htop m))
      ((hfs.mono hs'sub).of_le (htop m)) hfm w hws' (fun i hi => ?_) (fun i hi => hMf' w hws' i hi)
    have hft := hfm hws'
    rw [iteratedFDerivWithin_inter_open isOpen_ball hft.2]
    have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    exact (hj i hi' (f w) (htd _ hft).1 (htd _ hft).2.1).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Mv i|) (fun i _ => abs_nonneg _) hi'))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1 ∩ U))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ U) (u k))
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ U, u k z ∈ e '' K)
    (himg : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K')
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (u k) (closedBall 0 1) z‖ ≤ M :=
  exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le_aux H hH J hJ e ρ he K hK hKρ hK₀ U hU u hu hhol hb himg hgrad
