-- Prove2me | solution 1 for DbarRegularity.exists_jet_bounds_of_sobolevNorm_two
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T10:36:56.313021+00:00
-- url     : https://prove2.me/submissions/71822951-80c8-42af-b4d4-ca21baad79c1

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Theorems.hex_f2.hex_1e.Thm_FiniteEnergyPlane_exists_norm_le_sobolevNorm_closedBall
import Mathlib.Analysis.Normed.Operator.Prod



namespace DbarRegularity

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem norm_iteratedFDeriv_two_eq_jet_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) (x : ℂ) : ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := g) (x := x) (n := 1),
    ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ g) (x := x) (n := 0)]
  exact norm_iteratedFDeriv_zero

theorem exists_jet_bounds_of_sobolevNorm_two_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ φ : ℂ → E, ContDiffOn ℝ 2 φ (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ENNReal.ofReal ‖φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖fderiv ℝ φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      eLpNorm (fun z => fderiv ℝ (fun w => (φ w, fderiv ℝ φ w)) z) p (volume.restrict (ball 0 1)) ≤
        C * sobolevNorm 2 p (ball 0 1) φ := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C, hC0, hC⟩ := FiniteEnergyPlane.exists_norm_le_sobolevNorm_closedBall (E := E) p hp hp'
  refine ⟨C.toNNReal + 1, fun φ hφ => ?_⟩
  have hCK : ENNReal.ofReal C ≤ ((C.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal]; exact ENNReal.coe_le_coe.2 le_self_add
  have hK1 : (1 : ℝ≥0∞) ≤ ((C.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_add_self
  have hS12 : sobolevNorm 1 p (ball 0 1) φ ≤ sobolevNorm 2 p (ball 0 1) φ := by
    unfold sobolevNorm
    exact Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
  have hB : ContDiffOn ℝ 2 φ (ball 0 1) := hφ.mono ball_subset_closedBall
  have hd : ContDiffOn ℝ 1 (fderiv ℝ φ) (ball 0 1) :=
    hB.fderiv_of_isOpen isOpen_ball one_add_one_eq_two.le
  have h1 : eLpNorm (iteratedFDeriv ℝ 1 φ) p (volume.restrict (ball (0 : ℂ) 1)) = eLpNorm (fderiv ℝ φ) p (volume.restrict (ball (0 : ℂ) 1)) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := φ) (x := x) (n := 0)]
      exact norm_iteratedFDeriv_zero)
  have h2 : eLpNorm (iteratedFDeriv ℝ 2 φ) p (volume.restrict (ball (0 : ℂ) 1)) = eLpNorm (fderiv ℝ (fderiv ℝ φ)) p (volume.restrict (ball (0 : ℂ) 1)) :=
    by
      rw [← eLpNorm_norm (iteratedFDeriv ℝ 2 φ), ← eLpNorm_norm (fderiv ℝ (fderiv ℝ φ))]
      congr 1; funext x; exact norm_iteratedFDeriv_two_eq_jet_aux φ x
  have hS2 : eLpNorm (fderiv ℝ φ) p (volume.restrict (ball (0 : ℂ) 1)) + eLpNorm (fderiv ℝ (fderiv ℝ φ)) p (volume.restrict (ball (0 : ℂ) 1)) ≤
      sobolevNorm 2 p (ball 0 1) φ := by
    simp only [sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h1, h2, add_assoc]
    exact le_add_self
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
  · exact (hC φ hφ z hz).1.trans (mul_le_mul' hCK hS12)
  · have := (hC φ hφ z (ball_subset_closedBall hz)).2
    rw [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)] at this
    exact this.trans (mul_le_mul' hCK le_rfl)
  · have hp1 : (1 : ℝ≥0∞) ≤ p := le_trans (by norm_num) hp.le
    have hm1 : AEStronglyMeasurable (fun z => ‖fderiv ℝ φ z‖) (volume.restrict (ball (0 : ℂ) 1)) :=
      ((hB.continuousOn_fderiv_of_isOpen isOpen_ball one_le_two).norm).aestronglyMeasurable
        isOpen_ball.measurableSet
    have hm2 : AEStronglyMeasurable (fun z => ‖fderiv ℝ (fderiv ℝ φ) z‖) (volume.restrict (ball (0 : ℂ) 1)) :=
      ((hd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm).aestronglyMeasurable
        isOpen_ball.measurableSet
    have hpt : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), ‖fderiv ℝ (fun w => (φ w, fderiv ℝ φ w)) z‖ ≤
        ‖((fun z => ‖fderiv ℝ φ z‖) + fun z => ‖fderiv ℝ (fderiv ℝ φ) z‖) z‖ := by
      refine (ae_restrict_iff' isOpen_ball.measurableSet).2 (ae_of_all _ fun z hz => ?_)
      have hn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
      have hdf : DifferentiableAt ℝ φ z :=
        (hB.contDiffAt hn).differentiableAt (by norm_num)
      have hdd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
        (hd.contDiffAt hn).differentiableAt one_ne_zero
      rw [hdf.fderiv_prodMk hdd, ContinuousLinearMap.opNorm_prod, Pi.add_apply, Prod.norm_def]
      exact le_trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))) (Real.le_norm_self _)
    calc eLpNorm (fun z => fderiv ℝ (fun w => (φ w, fderiv ℝ φ w)) z) p (volume.restrict (ball (0 : ℂ) 1))
        ≤ eLpNorm ((fun z => ‖fderiv ℝ φ z‖) + fun z => ‖fderiv ℝ (fderiv ℝ φ) z‖) p (volume.restrict (ball (0 : ℂ) 1)) :=
          by
            refine eLpNorm_mono_enorm_ae ?_
            filter_upwards [hpt] with z hz
            exact enorm_le_iff_norm_le.2 hz
      _ ≤ eLpNorm (fun z => ‖fderiv ℝ φ z‖) p (volume.restrict (ball (0 : ℂ) 1)) +
            eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ φ) z‖) p (volume.restrict (ball (0 : ℂ) 1)) := eLpNorm_add_le hm1 hm2 hp1
      _ ≤ eLpNorm (fderiv ℝ φ) p (volume.restrict (ball (0 : ℂ) 1)) + eLpNorm (fderiv ℝ (fderiv ℝ φ)) p (volume.restrict (ball (0 : ℂ) 1)) := by
          exact add_le_add
            (eLpNorm_mono_enorm_ae (ae_of_all _ fun z => (enorm_norm (fderiv ℝ φ z)).le))
            (eLpNorm_mono_enorm_ae (ae_of_all _ fun z => (enorm_norm (fderiv ℝ (fderiv ℝ φ) z)).le))
      _ ≤ sobolevNorm 2 p (ball 0 1) φ := hS2
      _ ≤ _ := le_mul_of_one_le_left zero_le hK1

end DbarRegularity

open DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ φ : ℂ → E, ContDiffOn ℝ 2 φ (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ENNReal.ofReal ‖φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖fderiv ℝ φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      eLpNorm (fun z => fderiv ℝ (fun w => (φ w, fderiv ℝ φ w)) z) p (volume.restrict (ball 0 1)) ≤
        C * sobolevNorm 2 p (ball 0 1) φ :=
  exists_jet_bounds_of_sobolevNorm_two_aux p hp hp'
