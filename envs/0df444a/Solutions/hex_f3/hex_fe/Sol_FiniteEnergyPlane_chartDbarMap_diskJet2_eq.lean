-- Prove2me | solution 1 for FiniteEnergyPlane.chartDbarMap_diskJet2_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-09T21:16:14.423084+00:00
-- url     : https://prove2.me/submissions/09f4f71f-69e5-4b57-acf7-611278915a44

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib
import Theorems.hex_c4.hex_06.Thm_FiniteEnergyPlane_memLp_iteratedFDeriv_disk
import Theorems.hex_9d.hex_88.Thm_FiniteEnergyPlane_chartDbarPoint_eq_dbarJ
import Theorems.hex_2f.hex_62.Thm_FiniteEnergyPlane_contDiffAt_chartDbarPoint
import Theorems.hex_35.hex_2d.Thm_FiniteEnergyPlane_hasFDerivAt_chartDbarPoint_comp



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `diskLpOrZero` only depends on the a.e. class on the disk. -/
theorem hdd_diskLpOrZero_congr_ae {X : Type*} [NormedAddCommGroup X] {f g : ℂ → X}
    (h : f =ᵐ[diskMeasure] g) : diskLpOrZero f = diskLpOrZero g := by
  unfold diskLpOrZero
  by_cases hf : MemLp f 4 diskMeasure
  · have hg : MemLp g 4 diskMeasure := hf.ae_eq h
    rw [dif_pos hf, dif_pos hg, MemLp.toLp_eq_toLp_iff]; exact h
  · have hg : ¬ MemLp g 4 diskMeasure := fun hg => hf (hg.ae_eq h.symm)
    rw [dif_neg hf, dif_neg hg]

/-- `diskLpOrZero` commutes with real scalars. -/
theorem hdd_diskLpOrZero_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ)
    (f : ℂ → X) : diskLpOrZero (c • f) = c • diskLpOrZero f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    unfold diskLpOrZero
    rw [dif_pos (MemLp.zero : MemLp (0 : ℂ → X) 4 diskMeasure)]
    exact MemLp.toLp_zero _
  unfold diskLpOrZero
  by_cases hf : MemLp f 4 diskMeasure
  · rw [dif_pos (hf.const_smul c), dif_pos hf, MemLp.toLp_const_smul]
  · have : ¬ MemLp (c • f) 4 diskMeasure := by
      intro h'
      apply hf
      have := h'.const_smul c⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [dif_neg hf, dif_neg this, smul_zero]

/-- The representative of `diskLpOrZero f` is a.e. `f` when `f ∈ L⁴`. -/
theorem hdd_diskLpOrZero_ae_eq {X : Type*} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : MemLp f 4 diskMeasure) : (diskLpOrZero f : ℂ → X) =ᵐ[diskMeasure] f := by
  unfold diskLpOrZero; rw [dif_pos hf]; exact hf.coeFn_toLp

/-- An `L⁴` class equal a.e. to `h` is `diskLpOrZero h`. -/
theorem hdd_eq_diskLpOrZero_of_ae_eq {X : Type*} [NormedAddCommGroup X] (y : DiskLp X) {h : ℂ → X}
    (hy : (y : ℂ → X) =ᵐ[diskMeasure] h) : y = diskLpOrZero h := by
  have hm : MemLp h 4 diskMeasure := (Lp.memLp y).ae_eq hy
  unfold diskLpOrZero; rw [dif_pos hm]
  conv_lhs => rw [← Lp.toLp_coeFn y (Lp.memLp y)]
  rw [MemLp.toLp_eq_toLp_iff]; exact hy

instance hdd_isFiniteMeasure_disk : IsFiniteMeasure diskMeasure :=
  ⟨by simp [diskMeasure, measure_ball_lt_top]⟩

theorem hdd_uniqueDiffOn_closedBall : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall 0 one_ne_zero]; exact ⟨0, by simp⟩)

theorem hdd_iteratedFDerivWithin_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℂ → X) (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedFDerivWithin ℝ m g (closedBall 0 1) z = iteratedFDeriv ℝ m g z := by
  have h : closedBall (0 : ℂ) 1 =ᶠ[𝓝 z] (univ : Set ℂ) :=
    Filter.eventuallyEq_univ.2 (closedBall_mem_nhds_of_mem hz)
  rw [(iteratedFDerivWithin_eventually_congr_set h m).self_of_nhds, iteratedFDerivWithin_univ]

theorem hdd_iteratedFDeriv_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℂ → X) (z : ℂ) :
    iteratedFDeriv ℝ 1 g z = (continuousMultilinearCurryFin1 ℝ ℂ X).symm (fderiv ℝ g z) := by
  ext m; simp [iteratedFDeriv_one_apply]

theorem hdd_nat_le_inf (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

theorem hdd_memLp_of_iteratedFDeriv_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℂ → X} (h : MemLp (iteratedFDeriv ℝ 0 g) 4 diskMeasure) : MemLp g 4 diskMeasure := by
  have h2 : (fun z => (continuousMultilinearCurryFin0 ℝ ℂ X) (iteratedFDeriv ℝ 0 g z)) = g := by
    funext z; simp
  rw [← h2]
  exact (continuousMultilinearCurryFin0 ℝ ℂ X).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- On the 2-jet of a map `v` smooth on the closed disk with values in `B_r(0)` and with
`Φ (z, v z) ≠ 0`, the chart operator `chartDbarMap Φ J` is the 1-jet of
`z ↦ ∂ₛu + J(u) ∂ₜu` (derivatives within the closed disk) for `u = Φ(·, v ·)`, and this 1-jet lies
in `diskW1p`; that map is smooth on the closed disk. -/
theorem chartDbarMap_diskJet2_eq_aux (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hJ : ContDiffOn ℝ ∞ J {y | y ≠ 0}) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1))
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ≠ 0) :
    chartDbarMap Φ J (diskJet2 v) = diskJet1 (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I)) ∧
    ContDiffOn ℝ ∞ (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I))
      (closedBall 0 1) ∧
    chartDbarMap Φ J (diskJet2 v) ∈ diskW1p := by
  set u : ℂ → V 1 := fun z' => Φ (z', v z') with hu_def
  have hu : ContDiffOn ℝ ∞ u (closedBall 0 1) :=
    hΦ.comp (contDiffOn_id.prodMk hv) (fun z hz => ⟨hz, hvr z hz⟩)
  set g : ℂ → V 1 := fun z => fderivWithin ℝ u (closedBall 0 1) z 1 +
    J (Φ (z, v z)) (fderivWithin ℝ u (closedBall 0 1) z Complex.I) with hg_def
  have hDu : ContDiffOn ℝ ∞ (fderivWithin ℝ u (closedBall 0 1)) (closedBall 0 1) :=
    hu.fderivWithin hdd_uniqueDiffOn_closedBall (m := ∞) (by simp)
  have hg : ContDiffOn ℝ ∞ g (closedBall 0 1) :=
    (hDu.clm_apply contDiffOn_const).add
      ((hJ.comp hu (fun z hz => hne z hz)).clm_apply (hDu.clm_apply contDiffOn_const))
  set O : Set (ℂ × V 1) := ball (0 : ℂ) 1 ×ˢ ball (0 : V 1) r
  have hO : IsOpen O := isOpen_ball.prod isOpen_ball
  have hΦO : ContDiffOn ℝ ∞ Φ O := hΦ.mono (prod_mono ball_subset_closedBall le_rfl)
  have hJa : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ J (Φ (z, v z)) := fun z hz =>
    hJ.contDiffAt ((isOpen_compl_singleton (x := (0 : V 1))).mem_nhds
      (hne z (ball_subset_closedBall hz)))
  have hw : ∀ z ∈ ball (0 : ℂ) 1,
      HasFDerivAt v (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (iteratedFDeriv ℝ 1 v z)) z := by
    intro z hz
    have hvd : ContDiffAt ℝ ∞ v z := hv.contDiffAt (closedBall_mem_nhds_of_mem hz)
    rw [hdd_iteratedFDeriv_one, LinearIsometryEquiv.apply_symm_apply]
    exact (hvd.differentiableAt (by simp)).hasFDerivAt
  have hP : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt (iteratedFDeriv ℝ 1 v)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1)
        (iteratedFDeriv ℝ 2 v z)) z := by
    intro z hz
    have hvd : ContDiffAt ℝ ∞ v z := hv.contDiffAt (closedBall_mem_nhds_of_mem hz)
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 v) z :=
      (hvd.iteratedFDeriv_right (m := 1) (i := 1) ((show ((1 : WithTop ℕ∞) + 1) = ((2 : ℕ) : WithTop ℕ∞) by norm_num).le.trans
          (hdd_nat_le_inf 2))).differentiableAt
        (by simp)
    have h2 := congr_fun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := v) (n := 1)) z
    simp only [Function.comp_apply] at h2
    rw [← h2]; exact h1.hasFDerivAt
  have key1 : ∀ z ∈ ball (0 : ℂ) 1,
      chartDbarPoint Φ J (z, v z, iteratedFDeriv ℝ 1 v z) = g z := by
    intro z hz
    have hzO : (z, v z) ∈ O := ⟨hz, hvr z (ball_subset_closedBall hz)⟩
    have hΦd : DifferentiableAt ℝ Φ (z, v z) :=
      (hΦO.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hzO)
    rw [chartDbarPoint_eq_dbarJ Φ J v _ z (hw z hz) hΦd]
    show _ = fderivWithin ℝ u (closedBall 0 1) z 1 +
      J (Φ (z, v z)) (fderivWithin ℝ u (closedBall 0 1) z Complex.I)
    rw [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)]
    rfl
  have key2 : ∀ z ∈ ball (0 : ℂ) 1,
      (chartDbarJet Φ J z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z)).2 =
        iteratedFDeriv ℝ 1 g z := by
    intro z hz
    have hzO : (z, v z) ∈ O := ⟨hz, hvr z (ball_subset_closedBall hz)⟩
    have hGd : DifferentiableAt ℝ (chartDbarPoint Φ J) (z, v z, iteratedFDeriv ℝ 1 v z) :=
      (contDiffAt_chartDbarPoint Φ J hO hΦO (z, v z, iteratedFDeriv ℝ 1 v z) hzO
        (hJa z hz)).differentiableAt (by simp)
    have h := hasFDerivAt_chartDbarPoint_comp Φ J v (iteratedFDeriv ℝ 1 v)
      (iteratedFDeriv ℝ 2 v) z (hw z hz) (hP z hz) hGd
    have hev : (fun z' => chartDbarPoint Φ J (z', v z', iteratedFDeriv ℝ 1 v z')) =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using key1 z' hz'
    have h' := h.congr_of_eventuallyEq hev.symm
    rw [hdd_iteratedFDeriv_one g z, h'.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have heq : chartDbarMap Φ J (diskJet2 v) = diskJet1 g := by
    have m0 := hdd_diskLpOrZero_ae_eq (hdd_memLp_of_iteratedFDeriv_zero (memLp_iteratedFDeriv_disk hv (m := 0) (by simp)))
    have m1 := hdd_diskLpOrZero_ae_eq (memLp_iteratedFDeriv_disk hv (m := 1) (hdd_nat_le_inf 1))
    have m2 := hdd_diskLpOrZero_ae_eq (memLp_iteratedFDeriv_disk hv (m := 2) (hdd_nat_le_inf 2))
    simp only [chartDbarMap, diskJet2, diskJet1]
    refine Prod.ext (hdd_diskLpOrZero_congr_ae ?_) (hdd_diskLpOrZero_congr_ae ?_)
    · filter_upwards [m0, m1, m2, ae_restrict_mem measurableSet_ball] with z h0 h1 h2 hz
      simp only [h0, h1, h2]
      exact key1 z hz
    · filter_upwards [m0, m1, m2, ae_restrict_mem measurableSet_ball] with z h0 h1 h2 hz
      simp only [h0, h1, h2]
      exact key2 z hz
  refine ⟨heq, hg, ?_⟩
  rw [heq]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, hg, rfl⟩)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hJ : ContDiffOn ℝ ∞ J {y | y ≠ 0}) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1))
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ≠ 0) :
    chartDbarMap Φ J (diskJet2 v) = diskJet1 (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I)) ∧
    ContDiffOn ℝ ∞ (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I))
      (closedBall 0 1) ∧
    chartDbarMap Φ J (diskJet2 v) ∈ diskW1p :=
  chartDbarMap_diskJet2_eq_aux Φ J r hΦ hJ v hv hvr hne
