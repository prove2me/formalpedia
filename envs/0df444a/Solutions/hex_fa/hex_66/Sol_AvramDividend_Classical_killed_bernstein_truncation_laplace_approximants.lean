-- Prove2me | solution 1 for AvramDividend.Classical.killed_bernstein_truncation_laplace_approximants
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:13:16.308483+00:00
-- url     : https://prove2.me/submissions/4ebba653-43fe-4ef2-a965-4bc7f50c1610

import Mathlib
import Theorems.hex_9f.hex_7b.Thm_AvramDividend_Classical_avram_ws01e_cr_new_finite_killed_geometric_potential_exact_mass_laplace
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (κ : Measure ℝ) [SFinite κ]
    (hκsupp : κ (Iic (0 : ℝ)) = 0)
    (k : ℝ) (hk : 0 < k)
    (hFin : ∀ s : ℝ, 0 < s →
      (∫⁻ t : ℝ, ENNReal.ofReal (1 - Real.exp (-(s * t))) ∂κ) ≠ ⊤) :
    ∃ (F : ℝ → ℝ) (β : ℕ → Measure ℝ),
      F 0 = k ∧ ContinuousAt F 0 ∧
      (∀ s : ℝ, 0 ≤ s → 0 < F s) ∧
      (∀ n : ℕ, β n Set.univ = ENNReal.ofReal (k⁻¹)) ∧
      (∀ n : ℕ, β n (Iio (0 : ℝ)) = 0) ∧
      (∀ n : ℕ, ∀ s : ℝ, 0 < s →
        ENNReal.ofReal ((F s)⁻¹) ≤
        (∫⁻ x : ℝ,
          ENNReal.ofReal (Real.exp (-(s * x))) ∂β n)) ∧
      (∀ s : ℝ, 0 ≤ s →
        Tendsto
          (fun n : ℕ =>
            ∫⁻ x : ℝ,
              ENNReal.ofReal (Real.exp (-(s * x))) ∂β n)
          atTop (𝓝 (ENNReal.ofReal ((F s)⁻¹)))) ∧
      (∀ s : ℝ, 0 < s →
        ENNReal.ofReal ((F s)⁻¹) =
          (ENNReal.ofReal k +
            (∫⁻ t : ℝ,
              ENNReal.ofReal (1 - Real.exp (-(s * t))) ∂κ))⁻¹) := by
  classical
  have finite (μ : Measure ℝ) [IsFiniteMeasure μ]
      (hμ : μ (Iic (0 : ℝ)) = 0) :
      ∃ β : Measure ℝ,
        β univ = ENNReal.ofReal (k⁻¹) ∧
        β (Iio (0 : ℝ)) = 0 ∧
        ∀ s : ℝ, 0 < s →
          (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(s * x))) ∂β) =
            (ENNReal.ofReal k +
              ∫⁻ t : ℝ, ENNReal.ofReal (1 - Real.exp (-(s * t))) ∂μ)⁻¹ := by
    let δ : ℝ≥0∞ := ENNReal.ofReal k + μ univ
    have hm : μ univ ≠ ⊤ := measure_ne_top μ univ
    have hδfin : δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hm⟩
    have hgap : μ univ < δ := by
      simpa only [δ, zero_add] using
        (ENNReal.add_lt_add_right hm (ENNReal.ofReal_pos.mpr hk))
    have hδ : 0 < δ := lt_of_le_of_lt bot_le hgap
    have hsupp : μ (Iio (0 : ℝ)) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self hμ

    have cancel (a b : ℝ≥0∞) (hab : a + b = δ) :
        δ⁻¹ * (1 - δ⁻¹ * a)⁻¹ = b⁻¹ := by
      have hone : (1 : ℝ≥0∞) = δ⁻¹ * a + δ⁻¹ * b := by
        rw [← mul_add, hab, ENNReal.inv_mul_cancel hδ.ne' hδfin]
      have hsub : 1 - δ⁻¹ * a = δ⁻¹ * b :=
        ENNReal.sub_eq_of_eq_add_rev' ENNReal.one_ne_top hone
      rw [hsub,
        ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hδfin))
          (Or.inl (ENNReal.inv_ne_top.mpr hδ.ne')),
        inv_inv, ENNReal.inv_mul_cancel_left hδ.ne' hδfin]

    obtain ⟨β, hmass, hneg, hLap⟩ :=
      AvramDividend.Classical.avram_ws01e_cr_new_finite_killed_geometric_potential_exact_mass_laplace
        μ hsupp δ hδ hδfin hgap
    refine ⟨β, ?_, hneg, ?_⟩
    · rw [hmass, ENNReal.ofReal_inv_of_pos hk]
      exact cancel (μ univ) (ENNReal.ofReal k) (add_comm _ _)
    · intro s hs
      let f (t : ℝ) := ENNReal.ofReal (Real.exp (-(s * t)))
      let g (t : ℝ) := ENNReal.ofReal (1 - Real.exp (-(s * t)))
      have hf : Measurable f := by
        unfold f
        fun_prop
      have hpos : ∀ᵐ t : ℝ ∂μ, 0 < t := by
        apply ae_iff.mpr
        simpa only [not_lt, Set.Iic] using hμ
      have hparts : (∫⁻ t, f t ∂μ) + (∫⁻ t, g t ∂μ) = μ univ := by
        rw [← lintegral_add_left hf g]
        calc
          _ = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [hpos] with t ht
            have he : Real.exp (-(s * t)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le ht.le))
            calc
              f t + g t =
                  ENNReal.ofReal (Real.exp (-(s * t)) +
                    (1 - Real.exp (-(s * t)))) :=
                (ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr he)).symm
              _ = 1 := by
                rw [show Real.exp (-(s * t)) + (1 - Real.exp (-(s * t))) = 1
                      by ring, ENNReal.ofReal_one]
          _ = μ univ := lintegral_one
      calc
        _ = δ⁻¹ * (1 - δ⁻¹ * (∫⁻ t, f t ∂μ))⁻¹ := by
          simpa only [f, neg_mul] using hLap s hs
        _ = (ENNReal.ofReal k + ∫⁻ t, g t ∂μ)⁻¹ := by
          apply cancel
          calc
            _ = ENNReal.ofReal k + ((∫⁻ t, f t ∂μ) + (∫⁻ t, g t ∂μ)) := by
              ac_rfl
            _ = δ := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal k + z) hparts
  let d := fun s t : ℝ => ENNReal.ofReal (1 - Real.exp (-(s * t)))
  let J := fun (μ : Measure ℝ) (s : ℝ) => ∫⁻ t, d s t ∂μ
  let F := fun s : ℝ => k + (J κ s).toReal
  have hj0 : J κ 0 = 0 := by simp [J, d]
  have hf0 : F 0 = k := by simp [F, hj0]
  have hfpos (s : ℝ) : 0 < F s := add_pos_of_pos_of_nonneg hk ENNReal.toReal_nonneg
  have hid (s : ℝ) (hs : 0 < s) : ENNReal.ofReal ((F s)⁻¹) = (ENNReal.ofReal k + J κ s)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (hfpos s)]
    change (ENNReal.ofReal (k + (J κ s).toReal))⁻¹ = _
    rw [ENNReal.ofReal_add hk.le ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFin s hs)]
  have hcon : ContinuousAt F 0 := by
    have hpos : ∀ᵐ t : ℝ ∂κ, 0 < t := by
      apply ae_iff.mpr
      simpa only [not_lt, Set.Iic] using hκsupp
    have hj : Tendsto (J κ) (𝓝 0) (𝓝 (J κ 0)) := by
      apply tendsto_lintegral_filter_of_dominated_convergence (d 1)
      · exact Eventually.of_forall (fun s => by dsimp [d]; fun_prop)
      · filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
        filter_upwards [hpos] with t ht
        apply ENNReal.ofReal_le_ofReal
        apply sub_le_sub_left
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hs.le ht.le])
      · exact hFin 1 zero_lt_one
      · apply Eventually.of_forall
        intro t
        have hc : Continuous (fun s : ℝ => d s t) := ENNReal.continuous_ofReal.comp (show Continuous (fun s : ℝ => 1 - Real.exp (-(s * t))) by fun_prop)
        exact hc.tendsto 0
    exact tendsto_const_nhds.add ((ENNReal.continuousAt_toReal (hj0 ▸ ENNReal.zero_ne_top)).tendsto.comp hj)
  let μ := fun n : ℕ => ∑ i ∈ Finset.range n, sfiniteSeq κ i
  have hμle (n : ℕ) : μ n ≤ κ := by
    intro S
    calc
      μ n S = ∑ i ∈ Finset.range n, sfiniteSeq κ i S := Measure.finsetSum_apply _ _ _
      _ ≤ ∑' i, sfiniteSeq κ i S := ENNReal.sum_le_tsum _
      _ = κ S := by rw [← Measure.sum_apply_of_countable, sum_sfiniteSeq]
  have hμ (n : ℕ) : IsFiniteMeasure (μ n) := by
    constructor
    change (∑ i ∈ Finset.range n, sfiniteSeq κ i) univ < ⊤
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i _ => measure_lt_top _ _)
  have hβ (n : ℕ) := @finite (μ n) (hμ n) (le_antisymm ((hμle n _).trans hκsupp.le) bot_le)
  choose β hbmass hbsupp hLap using hβ
  refine ⟨F, β, hf0, hcon, fun s _ => hfpos s, hbmass, hbsupp, ?_, ?_, hid⟩
  · intro n s hs
    rw [hid s hs, hLap n s hs]
    exact ENNReal.inv_le_inv.mpr (add_le_add le_rfl (lintegral_mono' (hμle n) (fun _ => le_rfl)))
  · intro s hs
    rcases hs.eq_or_lt with he | hp
    · subst s
      simpa only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, hf0, hbmass] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ENNReal.ofReal (k⁻¹)) atTop (𝓝 (ENNReal.ofReal (k⁻¹))))
    · simp only [hLap _ s hp, hid s hp]
      apply tendsto_inv_iff.mpr
      apply tendsto_const_nhds.add
      have hsum : (∑' i, J (sfiniteSeq κ i) s) = J κ s := by
        unfold J
        rw [← lintegral_sum_measure, sum_sfiniteSeq]
      simpa only [J, μ, lintegral_finsetSum_measure] using (show Tendsto (fun n => ∑ i ∈ Finset.range n, J (sfiniteSeq κ i) s) atTop (𝓝 (J κ s)) from hsum ▸ ENNReal.tendsto_nat_tsum (fun i => J (sfiniteSeq κ i) s))
