-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_eLpNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T15:41:33.236052+00:00
-- url     : https://prove2.me/submissions/30b94e0c-03a6-463c-bb95-d4d4f0d849f4

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_0a.hex_40.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_subseq_tendsto
import Theorems.hex_b0.hex_9d.Thm_FiniteEnergyPlane_disk_riemannHilbert_eq_zero_of_zeros



/-! The uniform `L^p` estimate `disk_riemannHilbert_eLpNorm_le`, by contradiction. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem rhe_diffAt {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w (closedBall 0 1)) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : DifferentiableAt ℝ w ζ :=
  (hw.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hζ)
    ball_subset_closedBall)).differentiableAt (by norm_num)

theorem rhe_eLpNorm_lt_top {w : ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 1)) (p : ℝ≥0∞) :
    eLpNorm w p (volume.restrict (ball 0 1)) < ⊤ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hw
  refine (eLpNorm_le_of_ae_bound (C := B) ((ae_restrict_iff' measurableSet_ball).2
    (Eventually.of_forall fun x hx => hB x (ball_subset_closedBall hx)))).trans_lt ?_
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne

/-- The Cauchy–Riemann residual of a smooth map is continuous on the open disk. -/
theorem rhe_continuousOn_res {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (B : ℂ → ℂ →L[ℝ] ℂ) (hB : ContinuousOn B (closedBall 0 1)) :
    ContinuousOn (fun ζ => ds w ζ + Complex.I * dt w ζ + B ζ (w ζ)) (ball 0 1) := by
  have hD : ContinuousOn (fderiv ℝ w) (ball 0 1) :=
    (hw.mono ball_subset_closedBall).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h1 : ContinuousOn (fun ζ => fderiv ℝ w ζ 1) (ball 0 1) := hD.clm_apply continuousOn_const
  have hI : ContinuousOn (fun ζ => fderiv ℝ w ζ Complex.I) (ball 0 1) :=
    hD.clm_apply continuousOn_const
  exact (h1.add (continuousOn_const.mul hI)).add
    ((hB.mono ball_subset_closedBall).clm_apply (hw.continuousOn.mono ball_subset_closedBall))

theorem rhe_main (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) →
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun ζ => ds w ζ + Complex.I * dt w ζ + τ • A ζ (w ζ)) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) + ∑ j, ‖w (z j)‖ₑ + ‖w (ccwLoop 1 0)‖ₑ) := by
  set μ : Measure ℂ := volume.restrict (ball 0 1) with hμ
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact ENNReal.one_le_ofReal.2 (by linarith)
  -- the right-hand side
  set R : ℝ → (ℂ → ℂ) → ℝ≥0∞ := fun τ w =>
    eLpNorm (fun ζ => ds w ζ + Complex.I * dt w ζ + τ • A ζ (w ζ)) q μ +
      ∑ j, ‖w (z j)‖ₑ + ‖w (ccwLoop 1 0)‖ₑ with hR
  by_contra hcon
  push_neg at hcon
  choose τ hτ w hw hbd hlt using fun n : ℕ => hcon ((n : ℝ≥0) + 1)
  set N : ℕ → ℝ≥0∞ := fun n => eLpNorm (w n) q μ with hN
  have hNtop : ∀ n, N n ≠ ⊤ := fun n => (rhe_eLpNorm_lt_top (hw n).continuousOn q).ne
  have hN0 : ∀ n, N n ≠ 0 := fun n => (lt_of_le_of_lt zero_le (hlt n)).ne'
  -- normalization
  set c : ℕ → ℝ := fun n => (N n).toReal⁻¹ with hc
  have hcpos : ∀ n, 0 < c n := fun n =>
    inv_pos.2 (ENNReal.toReal_pos (hN0 n) (hNtop n))
  have hcN : ∀ n, ‖c n‖ₑ * N n = 1 := by
    intro n
    rw [Real.enorm_of_nonneg (hcpos n).le, hc, ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos (hN0 n) (hNtop n)), ENNReal.ofReal_toReal (hNtop n)]
    exact ENNReal.inv_mul_cancel (hN0 n) (hNtop n)
  set u : ℕ → ℂ → ℂ := fun n ζ => c n • w n ζ with hu
  have hus : ∀ n, ContDiffOn ℝ ∞ (u n) (closedBall 0 1) := fun n => (hw n).const_smul (c n)
  have hubd : ∀ n t, ∃ s : ℝ, u n (ccwLoop 1 t) = s • φ t := by
    intro n t
    obtain ⟨s, hs⟩ := hbd n t
    exact ⟨c n * s, by simp only [hu]; rw [hs, smul_smul]⟩
  have huN : ∀ n, eLpNorm (u n) q μ = 1 := by
    intro n
    have : u n = c n • w n := rfl
    rw [this, eLpNorm_const_smul, hcN]
  have huR : ∀ n τ', R τ' (u n) = ‖c n‖ₑ * R τ' (w n) := by
    intro n τ'
    have hres : eLpNorm (fun ζ => ds (u n) ζ + Complex.I * dt (u n) ζ + τ' • A ζ (u n ζ)) q μ =
        eLpNorm (c n • fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + τ' • A ζ (w n ζ)) q μ := by
      refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun ζ hζ => ?_))
      have hd := rhe_diffAt (hw n) hζ
      simp only [hu, ds, dt, Pi.smul_apply, fderiv_fun_const_smul hd, map_smul,
        ContinuousLinearMap.smul_apply]
      simp only [Complex.real_smul]
      ring
    simp only [hR]
    rw [hres, eLpNorm_const_smul]
    simp only [hu, enorm_smul, ← Finset.mul_sum]
    ring
  have hRu : ∀ n, R (τ n) (u n) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    rw [huR, ENNReal.le_inv_iff_mul_le]
    have h := (hlt n).le
    calc ‖c n‖ₑ * R (τ n) (w n) * ((n : ℝ≥0∞) + 1)
        = ‖c n‖ₑ * (((n : ℝ≥0) + 1 : ℝ≥0) * R (τ n) (w n)) := by push_cast; ring
      _ ≤ ‖c n‖ₑ * N n := by gcongr
      _ = 1 := hcN n
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
      (fun n => ENNReal.inv_le_inv.2 le_self_add)
  -- a convergent subsequence of `τ`
  obtain ⟨τ₀, hτ₀, σ, hσ, hτσ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq hτ
  set W : ℕ → ℂ → ℂ := fun i => u (σ i) with hW
  have hRW : Tendsto (fun i => R (τ (σ i)) (W i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hinv.comp hσ.tendsto_atTop)
      (fun _ => zero_le) (fun i => hRu (σ i))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hA.continuousOn
  -- the residual at the limit parameter
  have hres : Tendsto (fun i => eLpNorm (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ +
      (fun ζ => τ₀ • A ζ) ζ (W i ζ) - (0 : ℂ → ℂ) ζ) q μ) atTop (𝓝 0) := by
    have hle : ∀ i, eLpNorm (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ +
        (fun ζ => τ₀ • A ζ) ζ (W i ζ) - (0 : ℂ → ℂ) ζ) q μ ≤
        R (τ (σ i)) (W i) + ENNReal.ofReal (|τ₀ - τ (σ i)| * M) := by
      intro i
      have hsplit : (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ +
          (fun ζ => τ₀ • A ζ) ζ (W i ζ) - (0 : ℂ → ℂ) ζ) =
          (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ + τ (σ i) • A ζ (W i ζ)) +
          (fun ζ => (τ₀ - τ (σ i)) • A ζ (W i ζ)) := by
        funext ζ; simp only [Pi.add_apply, Pi.zero_apply, sub_zero, sub_smul]; abel
      rw [hsplit]
      have hm1 : AEStronglyMeasurable
          (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ + τ (σ i) • A ζ (W i ζ)) μ := by
        have := rhe_continuousOn_res (hus (σ i)) (fun ζ => τ (σ i) • A ζ)
          (hA.const_smul _).continuousOn
        exact this.aestronglyMeasurable measurableSet_ball
      have hc2 : ContinuousOn (fun ζ => (τ₀ - τ (σ i)) • A ζ (W i ζ)) (ball 0 1) :=
        ((hA.continuousOn.clm_apply (hus (σ i)).continuousOn).mono
          ball_subset_closedBall).const_smul (τ₀ - τ (σ i))
      have hm2 : AEStronglyMeasurable (fun ζ => (τ₀ - τ (σ i)) • A ζ (W i ζ)) μ :=
        hc2.aestronglyMeasurable measurableSet_ball
      refine (eLpNorm_add_le hm1 hm2 hq1).trans (add_le_add ?_ ?_)
      · simp only [hR]; rw [add_assoc]; exact le_self_add
      · have hb : ∀ᵐ ζ ∂μ, ‖(τ₀ - τ (σ i)) • A ζ (W i ζ)‖ ≤ (|τ₀ - τ (σ i)| * M) * ‖W i ζ‖ := by
          refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ζ hζ => ?_)
          rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left (((A ζ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hM ζ (ball_subset_closedBall hζ)) (norm_nonneg _)))
            (abs_nonneg _)
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb _).trans ?_
        rw [huN, mul_one]
    have h2 : Tendsto (fun i => ENNReal.ofReal (|τ₀ - τ (σ i)| * M)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun i => |τ₀ - τ (σ i)|) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := τ₀)).sub hτσ
        rw [sub_self] at this
        simpa using this.abs
      simpa using this.mul_const M
    have h3 := hRW.add h2
    rw [add_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) hle
  obtain ⟨ψ, hψ, v, hv, hveq, hvbd, hunif, hLp⟩ := disk_riemannHilbert_exists_subseq_tendsto
    (fun ζ => τ₀ • A ζ) (hA.const_smul τ₀) φ hφ k hk p hp 0 contDiffOn_const W
    (fun i => hus (σ i)) (fun i => hubd (σ i)) ⟨1, fun i => by rw [huN]; simp⟩ hres
  -- the limit vanishes at the marked points
  have hpt : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun i => ‖W (ψ i) ζ‖ₑ) atTop (𝓝 0) → v ζ = 0 := by
    intro ζ hζ h0
    have h1 : Tendsto (fun i => ‖W (ψ i) ζ‖ₑ) atTop (𝓝 ‖v ζ‖ₑ) :=
      (continuous_enorm.tendsto _).comp (hunif.tendsto_at hζ)
    exact enorm_eq_zero.1 (tendsto_nhds_unique h1 h0)
  have hRψ : Tendsto (fun i => R (τ (σ (ψ i))) (W (ψ i))) atTop (𝓝 0) :=
    hRW.comp hψ.tendsto_atTop
  have hvz : ∀ j, v (z j) = 0 := by
    intro j
    refine hpt _ (ball_subset_closedBall (hzD j)) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRψ (fun _ => zero_le)
      (fun i => ?_)
    simp only [hR]
    calc ‖W (ψ i) (z j)‖ₑ ≤ ∑ j, ‖W (ψ i) (z j)‖ₑ :=
          Finset.single_le_sum (f := fun j => ‖W (ψ i) (z j)‖ₑ) (fun _ _ => zero_le)
            (Finset.mem_univ j)
      _ ≤ _ := le_add_self.trans le_self_add
  have h1mem : ccwLoop 1 0 ∈ sphere (0 : ℂ) 1 := by simp [ccwLoop]
  have hv1 : v (ccwLoop 1 0) = 0 := by
    refine hpt _ (sphere_subset_closedBall h1mem) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRψ (fun _ => zero_le)
      (fun i => ?_)
    simp only [hR]
    exact le_add_self
  -- unique continuation forces `v = 0`
  have hv0 := disk_riemannHilbert_eq_zero_of_zeros (fun ζ => τ₀ • A ζ) (hA.const_smul τ₀) φ hφ k
    hk v hv (fun ζ hζ => by simpa using hveq ζ hζ) hvbd (Finset.univ.image z) {ccwLoop 1 0}
    (fun ζ hζ => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hζ
      exact hzD j)
    (fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; exact h1mem)
    (by
      rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
      omega)
    (fun ζ hζ => by
      rcases Finset.mem_union.1 hζ with h | h
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        exact hvz j
      · rw [Finset.mem_singleton.1 h]; exact hv1)
  have hconst : ∀ i, eLpNorm (fun ζ => W (ψ i) ζ - v ζ) q μ = 1 := by
    intro i
    rw [← huN (σ (ψ i))]
    refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun ζ hζ => ?_))
    simp [hv0 ζ (ball_subset_closedBall hζ), hW]
  exact one_ne_zero (tendsto_nhds_unique
    ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).congr fun i => (hconst i).symm) hLp)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) →
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun ζ => ds w ζ + Complex.I * dt w ζ + τ • A ζ (w ζ)) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) + ∑ j, ‖w (z j)‖ₑ + ‖w (ccwLoop 1 0)‖ₑ) :=
  rhe_main A hA φ hφ k hk z hz hzD p hp
