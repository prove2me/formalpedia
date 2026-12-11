-- Prove2me | solution 1 for Helfgott.etaPlus_sq_log_analytic_decomp_book
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T03:45:53.870066+00:00
-- url     : https://prove2.me/submissions/1892b022-9c5e-4030-81d0-2948ea22f7a4

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore

open Real MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

private lemma majorKernel_eq_hBase_d (u : ℝ) :
    majorKernel u = TernaryGoldbach.Helfgott.hBase u := by
  unfold majorKernel TernaryGoldbach.Helfgott.hBase
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 2 <;> simp [hu]

private lemma bandKernel_eq_F_of_ne_one_d {H w : ℝ} (hH : H ≠ 0) (hw0 : 0 < w) (hw1 : w ≠ 1) :
    bandKernel H w = TernaryGoldbach.Helfgott.F H w := by
  have hlog : Real.log w ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hw0 hw1
  unfold bandKernel TernaryGoldbach.Helfgott.F
  rw [Real.sinc_of_ne_zero (mul_ne_zero hH hlog)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hH, hlog, hpi]

private lemma ae_ne_one_Ioi_d : ∀ᵐ w ∂(volume.restrict (Set.Ioi (0 : ℝ))), w ≠ (1 : ℝ) := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have hset : {w : ℝ | ¬w ≠ 1} = {(1 : ℝ)} := by
    ext w
    simp
  rw [hset]
  exact measure_singleton (1 : ℝ)

private lemma bandLimitedMajorKernel_200_eq_hH_d (t : ℝ) :
    bandLimitedMajorKernel 200 t = TernaryGoldbach.Helfgott.hH 200 t := by
  unfold bandLimitedMajorKernel mellinConv TernaryGoldbach.Helfgott.hH
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_one_Ioi_d] with w hw0 hw1
  rw [majorKernel_eq_hBase_d (t / w), bandKernel_eq_F_of_ne_one_d (by norm_num) hw0 hw1]

private lemma etaPlus_eq_tg_etaPlus : etaPlus = TernaryGoldbach.Helfgott.etaPlus := by
  funext t
  unfold etaPlus TernaryGoldbach.Helfgott.etaPlus
  rw [bandLimitedMajorKernel_200_eq_hH_d t]

open TernaryGoldbach.MajorArcs in
theorem etaPlus_sq_log_analytic_decomp_book_proof {x : ℝ} (hx : (1 : ℝ) ≤ x) :
    ∃ A B C0 C1 Q0 Q1 : ℝ,
      (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
        Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1 := by
  refine ⟨∫ u, gL u * W0 u,
          ∫ u, gL u * W1 u,
          ∫ u, Dg u * W0 u,
          ∫ u, Dg u * W1 u,
          ∫ u, Dg u ^ 2 * Ew u,
          ∫ u, Dg u ^ 2 * Ew u * u, ?_⟩
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  rw [etaPlus_eq_tg_etaPlus, integral_etaPlus_sq_log_eq hx0]
  have iA : Integrable fun u => gL u * W0 u := memLp_gL.integrable_mul memLp_W0
  have iB : Integrable fun u => gL u * W1 u := memLp_gL.integrable_mul memLp_W1
  have iC : Integrable fun u => Dg u * W0 u := memLp_Dg.integrable_mul memLp_W0
  have iD : Integrable fun u => Dg u * W1 u := memLp_Dg.integrable_mul memLp_W1
  have mE : AEStronglyMeasurable (fun u => Dg u ^ 2 * Ew u) :=
    ((continuous_Dg.pow 2).mul continuous_Ew).aestronglyMeasurable
  have iE : Integrable fun u => Dg u ^ 2 * Ew u :=
    Integrable.mono' (integrable_Dg_sq.mul_const (1 / 2)) mE (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Ew_nonneg u))]
      exact mul_le_mul_of_nonneg_left (Ew_le u) (sq_nonneg _))
  have mF : AEStronglyMeasurable (fun u => Dg u ^ 2 * Ew u * u) :=
    (((continuous_Dg.pow 2).mul continuous_Ew).mul continuous_id).aestronglyMeasurable
  have hF : ∀ u, |Dg u ^ 2 * Ew u * u| ≤ Dg u ^ 2 * 0.37 := by
    intro u
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Ew_nonneg u), mul_assoc,
      mul_comm (Ew u)]
    exact mul_le_mul_of_nonneg_left (abs_mul_Ew_le u) (sq_nonneg _)
  have iF : Integrable fun u => Dg u ^ 2 * Ew u * u :=
    Integrable.mono' (integrable_Dg_sq.mul_const 0.37) mF
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF u)
  have hexp : (fun u => (gL u + Dg u) ^ 2 * Ew u * (L + u)) = fun u =>
      L * (gL u * W0 u) + gL u * W1 u + (2 * L) * (Dg u * W0 u) + 2 * (Dg u * W1 u) +
        L * (Dg u ^ 2 * Ew u) + Dg u ^ 2 * Ew u * u := by
    ext u
    simp only [W0, W1]
    ring
  rw [hexp, integral_six_add (iA.const_mul L) iB (iC.const_mul (2 * L)) (iD.const_mul 2)
      (iE.const_mul L) iF,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

end Helfgott

open Helfgott

theorem solution {x : ℝ} (hx : (1 : ℝ) ≤ x) :
    ∃ A B C0 C1 Q0 Q1 : ℝ,
      (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
        Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1 :=
  Helfgott.etaPlus_sq_log_analytic_decomp_book_proof hx
