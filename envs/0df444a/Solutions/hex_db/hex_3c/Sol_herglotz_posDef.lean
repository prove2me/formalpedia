-- Prove2me | solution 1 for herglotz_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:15:18.759713+00:00
-- url     : https://prove2.me/submissions/0f1649c3-28a8-4c1a-9a90-42bd11b87a17

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_1d.hex_65.Thm_herglotz_runge
public import Theorems.hex_f4.hex_9e.Thm_posDef_open
public import Theorems.hex_99.hex_a8.Thm_continuous_circleCurve
public import Theorems.hex_e2.hex_b3.Thm_continuous_dAng
public import Theorems.hex_e5.hex_67.Thm_continuous_trc_herglotz
public import Theorems.hex_a1.hex_ec.Thm_continuous_bdDer_herglotz
public import Theorems.hex_47.hex_f2.Thm_bdMat_close
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {m : ℕ} (φ : Fin m → ℂ → ℂ)
    (hφ : ∀ i, IsHelmholtzOn k (φ i) (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) (C : ℝ)
    (hpos : ∀ c : Fin m → ℂ, c ≠ 0 →
      0 < qform (bdMat (fun i => trc F (φ i) r) (fun i => bdDer F (φ i) r) C) c) :
    ∃ a : Fin m → CircFun, ∀ c : Fin m → ℂ, c ≠ 0 →
      0 < qform (bdMat (fun i => trc F (herglotzWave k (a i)) r)
        (fun i => bdDer F (herglotzWave k (a i)) r) C) c := by
  obtain ⟨η, hη, hB⟩ := posDef_open _ hpos
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans hrs.2⟩
  have hball1 : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hΩ : IsOpen (F '' ball 0 rs) :=
    isOpen_image_of_injOn isOpen_ball (convex_ball _ _).isPreconnected
      (hF.mono hball1) (hinj.mono hball1) (ball_subset_ball hrs.2) isOpen_ball
  have hγ := continuous_circleCurve F hDU hF hr1
  have hdA := continuous_dAng F hU hDU hF hr1
  have hγΩ : ∀ θ : ℝ, F (r * exp (θ * I)) ∈ F '' ball 0 rs := fun θ =>
    ⟨_, by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1, hr.2], rfl⟩
  have hγK : ∀ θ : ℝ, F (r * exp (θ * I)) ∈ F '' closedBall 0 r := fun θ =>
    ⟨_, by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1], rfl⟩
  -- continuity of the data of `φ_i`
  have hφc : ∀ i, Continuous (trc F (φ i) r) := fun i =>
    (hφ i).1.continuousOn.comp_continuous hγ hγΩ
  have hφd : ∀ i, ContinuousOn (fderiv ℝ (φ i)) (F '' ball 0 rs) := fun i =>
    (hφ i).1.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have hφdc : ∀ i, Continuous fun θ : ℝ => fderiv ℝ (φ i) (F (r * exp (θ * I))) :=
    fun i => (hφd i).comp_continuous hγ hγΩ
  have hφD : ∀ i, Continuous (bdDer F (φ i) r) := fun i =>
    ((hφdc i).clm_apply (continuous_const.mul hdA)).sub
      (continuous_const.mul ((hφdc i).clm_apply hdA))
  -- bounds
  obtain ⟨B, hBd⟩ : ∃ B, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      ‖∑ i, (‖trc F (φ i) r θ‖ + ‖bdDer F (φ i) r θ‖)‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn (Continuous.continuousOn (by
      refine continuous_finset_sum _ fun i _ => ?_
      exact (hφc i).norm.add (hφD i).norm))
  have hBi : ∀ i, ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖trc F (φ i) r θ‖ ≤ B ∧ ‖bdDer F (φ i) r θ‖ ≤ B := by
    intro i θ hθ
    have h1 := hBd θ hθ
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at h1
    have h2 := Finset.single_le_sum (f := fun i => ‖trc F (φ i) r θ‖ + ‖bdDer F (φ i) r θ‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    constructor <;> linarith [norm_nonneg (trc F (φ i) r θ), norm_nonneg (bdDer F (φ i) r θ)]
  obtain ⟨M, hM⟩ : ∃ M, ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖dAng F r θ‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hdA.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by positivity⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBd 0 ⟨le_rfl, by positivity⟩)
  set K := (1 + |C|) * (2 * B + 1) * (2 * π) with hK
  have hK0 : 0 < K := by positivity
  set ε := min 1 (η / (2 * K)) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : K * ε < η := by
    calc K * ε ≤ K * (η / (2 * K)) := by gcongr; exact min_le_right _ _
      _ = η / 2 := by field_simp
      _ < η := by linarith
  set ε0 := ε / (1 + 2 * M) with hε0def
  have hε00 : 0 < ε0 := by positivity
  have hrun := fun i => herglotz_runge F U hU hDU hF hinj hk hrs (hφ i) hr hε00
  choose a ha using hrun
  refine ⟨a, hB _ fun i j => ?_⟩
  have hcl := bdMat_close (fun i => trc F (φ i) r) (fun i => bdDer F (φ i) r)
    (fun i => trc F (herglotzWave k (a i)) r) (fun i => bdDer F (herglotzWave k (a i)) r)
    hφc hφD (fun i => (continuous_trc_herglotz F hDU hF k hr1 (a i)))
    (fun i => continuous_bdDer_herglotz F hU hDU hF k hr1 (a i)) C hBi (ε := ε) ?_ hε1 i j
  · calc _ ≤ (1 + |C|) * ((2 * B + 1) * ε) * (2 * π) := hcl
      _ = K * ε := by rw [hK]; ring
      _ < η := hεK
  · intro i θ hθ
    obtain ⟨h1, h2⟩ := ha i _ (hγK θ)
    have hε0ε : ε0 ≤ ε := by
      rw [hε0def]; exact div_le_self hε0.le (by linarith)
    refine ⟨(h1.le.trans hε0ε), ?_⟩
    simp only [bdDer]
    set L := fderiv ℝ (herglotzWave k (a i)) (F (r * exp (θ * I))) -
      fderiv ℝ (φ i) (F (r * exp (θ * I)))
    have : fderiv ℝ (herglotzWave k (a i)) (F (r * exp (θ * I))) (-I * dAng F r θ) -
        I * fderiv ℝ (herglotzWave k (a i)) (F (r * exp (θ * I))) (dAng F r θ) -
        (fderiv ℝ (φ i) (F (r * exp (θ * I))) (-I * dAng F r θ) -
        I * fderiv ℝ (φ i) (F (r * exp (θ * I))) (dAng F r θ)) =
        L (-I * dAng F r θ) - I * L (dAng F r θ) := by
      simp only [L, ContinuousLinearMap.sub_apply]; ring
    rw [this]
    have hdM := hM θ hθ
    calc ‖L (-I * dAng F r θ) - I * L (dAng F r θ)‖
        ≤ ‖L‖ * ‖-I * dAng F r θ‖ + ‖L‖ * ‖dAng F r θ‖ := by
          refine (norm_sub_le _ _).trans (add_le_add (L.le_opNorm _) ?_)
          rw [norm_mul, Complex.norm_I, one_mul]; exact L.le_opNorm _
      _ ≤ ε0 * M + ε0 * M := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
          gcongr
      _ ≤ ε := by
          rw [hε0def, ← add_mul, ← two_mul]
          rw [show 2 * (ε / (1 + 2 * M)) * M = ε * (2 * M / (1 + 2 * M)) by ring]
          exact mul_le_of_le_one_right hε0.le
            ((div_le_one (by positivity)).2 (by linarith))
