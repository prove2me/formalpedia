-- Prove2me | solution 1 for OAI.TriangularHilbert.Heat.planeIntegral_weight_slice
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:14:38.131217+00:00
-- url     : https://prove2.me/submissions/48fbc96f-6972-4304-8283-72e4c6f2dce2

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump

open OAI OAI.TriangularHilbert OAI.TriangularHilbert.Heat
universe uι
open MatrixEnergy MeasureTheory
open scoped BigOperators
variable {ι : Type uι} [Fintype ι]
theorem h43_dint {s : ℝ} (hs : 0 < s) (a : ℝ) : Integrable (fun x : ℝ => density s (a - x)) := by
  have h1 : Integrable (fun y : ℝ => Real.exp (-(1/(2*s)) * y^2)) := integrable_exp_neg_mul_sq (by positivity)
  have h2 := (h1.comp_sub_left a).const_mul (Real.sqrt (2 * Real.pi * s))⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [density]; congr 2; field_simp

theorem h43_wbdd {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 0 < s) (c x : ℝ) :
    ‖weight h c x s‖ ≤ h * (Real.sqrt (2 * Real.pi * s))⁻¹ := by
  unfold weight
  rw [Real.norm_of_nonneg (mul_nonneg hh.le (density_nonneg hs.le _))]
  apply mul_le_mul_of_nonneg_left _ hh.le
  unfold density
  have : Real.exp (-(c - x) ^ 2 / (2 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg (c - x)]
    · positivity
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ := by positivity
  nlinarith

theorem h43_w3int {h : ℝ} (hh : 0 < h) (a b c d : ℝ)
    (σ : Three → ℝ) (hσ : ∀ v, 0 < σ v) (v : Three) :
    Integrable (fun z : ℝ×ℝ => weight h a (chart 2 d z 0) (σ 0)*
      weight h b (chart 2 d z 1) (σ 1)*weight h c (chart 2 d z v) (σ v)) := by
  have hP : Integrable (fun z : ℝ×ℝ => weight h a (chart 2 d z 0) (σ 0)*weight h b (chart 2 d z 1) (σ 1)) := by
    have := ((h43_dint (hσ 0) a).const_mul h).mul_prod ((h43_dint (hσ 1) b).const_mul h)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [chart, weight]
  have hm : AEStronglyMeasurable (fun z : ℝ×ℝ => weight h c (chart 2 d z v) (σ v)) := by
    refine Continuous.aestronglyMeasurable ?_
    unfold weight density chart
    fin_cases v <;> simp <;> fun_prop
  exact hP.mul_bdd hm (Filter.Eventually.of_forall fun z => h43_wbdd hh (hσ v) c _)

theorem solution {h : ℝ} (hh : 0 < h) (a b d : ℝ)
    (c f : ι → ℝ) (σ : Three → ℝ) (hσ : ∀ v, 0 < σ v) (v : Three) :
    planeIntegral (fun p => weight h a (p 0) (σ 0)*weight h b (p 1) (σ 1)*
      ∑ m, f m*weight h (c m) (p v) (σ v)) d =
      ∑ m, f m*planeIntegral (fun p => weight h a (p 0) (σ 0)*weight h b (p 1) (σ 1)*weight h (c m) (p v) (σ v)) d := by
  unfold planeIntegral
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun m _ => (h43_w3int hh a b (c m) d σ hσ v).const_mul (f m))]
  congr 1; funext z
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => by ring)

