-- Prove2me | solution 1 for LCAntiConc.isotropic_smoothed_projection_moments
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T12:34:06.628145+00:00
-- url     : https://prove2.me/submissions/95dfa478-d576-493b-b0fd-03a83147707d

import Mathlib
import Definitions.hex_46.hex_d9.Def_LCAntiConc_IsIsotropic
open MeasureTheory ProbabilityTheory
open scoped ENNReal

section -- ProjectionMoments


namespace LCAntiConc.ProjectionMoments

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}

private theorem inner_eq_coordinate_sum (c x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ c x = ∑ i, c i * x i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

/-- The projection of a centered isotropic law has mean zero and second moment `‖c‖²`. -/
theorem projection_moments (hμ : IsIsotropic μ) (c : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x => inner ℝ c x) 2 μ ∧
      (∫ x, inner ℝ c x ∂μ) = 0 ∧
      (∫ x, (inner ℝ c x) ^ 2 ∂μ) = ‖c‖ ^ 2 := by
  classical
  let : IsProbabilityMeasure μ := hμ.1
  have hcoord (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i) μ := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => x i) μ :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).aestronglyMeasurable
    have hs : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (x i) ^ 2) μ := by
      simpa only [pow_two] using hμ.2.1 i i
    exact ((memLp_two_iff_integrable_sq hm).2 hs).integrable (by norm_num)
  have hterm (i j : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) => (c i * c j) * (x i * x j)) μ :=
    (hμ.2.1 i j).const_mul _
  have hrow (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ∑ j, (c i * c j) * (x i * x j)) μ :=
    integrable_finsetSum _ (fun j _ => hterm i j)
  have hsq (x : EuclideanSpace ℝ (Fin d)) :
      (inner ℝ c x) ^ 2 = ∑ i, ∑ j, (c i * c j) * (x i * x j) := by
    rw [inner_eq_coordinate_sum, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 ?_, ?_, ?_⟩
  · simp_rw [hsq]
    exact integrable_finsetSum _ (fun i _ => hrow i)
  · simp_rw [inner_eq_coordinate_sum]
    rw [integral_finsetSum _ (fun i _ => (hcoord i).const_mul (c i))]
    simp only [integral_const_mul, hμ.2.2.1, mul_zero, Finset.sum_const_zero]
  · simp_rw [hsq]
    rw [integral_finsetSum _ (fun i _ => hrow i), EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hterm i j)]
    simp only [integral_const_mul, hμ.2.2.2, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq, pow_two]

/-- The Gaussian-smoothed projection in Definition 4.1 is centered and has unit second moment. -/
theorem smoothed_moments (hμ : IsIsotropic μ) (c : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ ≤ 1) :
    let Z := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      inner ℝ c p.1 + Real.sqrt (1 - ‖c‖ ^ 2) * p.2
    let P := μ.prod (gaussianReal 0 1)
    MemLp Z 2 P ∧ Integrable Z P ∧ (∫ p, Z p ∂P) = 0 ∧ (∫ p, Z p ^ 2 ∂P) = 1 := by
  let : IsProbabilityMeasure μ := hμ.1
  let f := fun x : EuclideanSpace ℝ (Fin d) => inner ℝ c x
  let G := gaussianReal 0 1
  let a := Real.sqrt (1 - ‖c‖ ^ 2)
  let g := fun t : ℝ => a * t
  obtain ⟨hf, hf0, hf2⟩ := projection_moments hμ c
  change MemLp f 2 μ at hf
  change ∫ x, f x ∂μ = 0 at hf0
  change ∫ x, f x ^ 2 ∂μ = ‖c‖ ^ 2 at hf2
  have hG : MemLp (fun t : ℝ => t) 2 G := memLp_id_gaussianReal 2
  have hG0 : ∫ t, t ∂G = 0 := integral_id_gaussianReal
  have hG2 : ∫ t, t ^ 2 ∂G = 1 := by
    rw [← variance_of_integral_eq_zero measurable_id'.aemeasurable hG0]
    exact variance_fun_id_gaussianReal
  have hg : MemLp g 2 G := hG.const_mul a
  have hg0 : ∫ t, g t ∂G = 0 := by
    calc
      (∫ t, g t ∂G) = a * (∫ t, t ∂G) := integral_const_mul a (fun t : ℝ => t)
      _ = 0 := by rw [hG0, mul_zero]
  have hg2 : ∫ t, g t ^ 2 ∂G = a ^ 2 := by
    simp only [g, mul_pow, integral_const_mul, hG2, mul_one]
  have ha2 : a ^ 2 = 1 - ‖c‖ ^ 2 := by
    have h : 0 ≤ 1 - ‖c‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1 + ‖c‖ by positivity)]
    exact Real.sq_sqrt h
  change MemLp (fun p => f p.1 + g p.2) 2 (μ.prod G) ∧
    Integrable (fun p => f p.1 + g p.2) (μ.prod G) ∧
    (∫ p, f p.1 + g p.2 ∂(μ.prod G)) = 0 ∧
    (∫ p, (f p.1 + g p.2) ^ 2 ∂(μ.prod G)) = 1
  have hX := hf.comp_fst G
  have hY := hg.comp_snd μ
  have hZ : MemLp (fun p => f p.1 + g p.2) 2 (μ.prod G) := hX.add hY
  have hX1 := hX.integrable (by norm_num)
  have hY1 := hY.integrable (by norm_num)
  have hX2 := hX.integrable_sq
  have hY2 := hY.integrable_sq
  have hXY : Integrable (fun p => 2 * (f p.1 * g p.2)) (μ.prod G) :=
    ((hf.integrable (by norm_num)).mul_prod (hg.integrable (by norm_num))).const_mul 2
  have hXY0 : ∫ p, 2 * (f p.1 * g p.2) ∂(μ.prod G) = 0 := by
    rw [integral_const_mul, integral_prod_mul f g, hf0]
    simp
  have hfst (F : EuclideanSpace ℝ (Fin d) → ℝ) :
      ∫ p, F p.1 ∂(μ.prod G) = ∫ x, F x ∂μ := by
    rw [integral_fun_fst]
    simp
  have hsnd (F : ℝ → ℝ) : ∫ p, F p.2 ∂(μ.prod G) = ∫ t, F t ∂G := by
    rw [integral_fun_snd]
    simp
  refine ⟨hZ, hZ.integrable (by norm_num), ?_, ?_⟩
  · rw [integral_add hX1 hY1, hfst f, hsnd g, hf0, hg0, add_zero]
  · have hexpand (p : EuclideanSpace ℝ (Fin d) × ℝ) :
        (f p.1 + g p.2) ^ 2 = (f p.1 ^ 2 + 2 * (f p.1 * g p.2)) + g p.2 ^ 2 := by
      ring
    have hleft : Integrable (fun p => f p.1 ^ 2 + 2 * (f p.1 * g p.2)) (μ.prod G) :=
      hX2.add hXY
    simp_rw [hexpand]
    rw [integral_add hleft hY2, integral_add hX2 hXY, hXY0, add_zero]
    rw [hfst (fun x => f x ^ 2), hsnd (fun t => g t ^ 2), hf2, hg2, ha2]
    ring

/-- The same moments stated directly for the pushforward scalar law. -/
theorem smoothed_map_moments (hμ : IsIsotropic μ) (c : EuclideanSpace ℝ (Fin d))
    (hc : ‖c‖ ≤ 1) :
    let Z := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      inner ℝ c p.1 + Real.sqrt (1 - ‖c‖ ^ 2) * p.2
    let ν := (μ.prod (gaussianReal 0 1)).map Z
    IsProbabilityMeasure ν ∧ MemLp (fun t : ℝ => t) 2 ν ∧ Integrable (fun t : ℝ => t) ν ∧
      (∫ t, t ∂ν) = 0 ∧ (∫ t, t ^ 2 ∂ν) = 1 := by
  let : IsProbabilityMeasure μ := hμ.1
  let P := μ.prod (gaussianReal 0 1)
  let Z := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
    inner ℝ c p.1 + Real.sqrt (1 - ‖c‖ ^ 2) * p.2
  have hm : AEMeasurable Z P := by
    dsimp [Z]
    fun_prop
  have h := smoothed_moments hμ c hc
  change MemLp Z 2 P ∧ Integrable Z P ∧ (∫ p, Z p ∂P) = 0 ∧ (∫ p, Z p ^ 2 ∂P) = 1 at h
  have hP : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hm
  have hL : MemLp (fun t : ℝ => t) 2 (P.map Z) :=
    (memLp_map_measure_iff (by fun_prop) hm).2 h.1
  refine ⟨hP, hL, hL.integrable (by norm_num), ?_, ?_⟩
  · rw [integral_map hm (by fun_prop)]
    exact h.2.2.1
  · rw [integral_map hm (by fun_prop)]
    exact h.2.2.2

end LCAntiConc.ProjectionMoments

#print axioms LCAntiConc.ProjectionMoments.projection_moments
#print axioms LCAntiConc.ProjectionMoments.smoothed_moments
#print axioms LCAntiConc.ProjectionMoments.smoothed_map_moments

end

namespace LCAntiConc

theorem _root_.solution {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : IsIsotropic μ)
    (c : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ ≤ 1) :
    let Z := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      inner ℝ c p.1 + Real.sqrt (1 - ‖c‖ ^ 2) * p.2
    let ν := (μ.prod (gaussianReal 0 1)).map Z
    IsProbabilityMeasure ν ∧ MemLp (fun t : ℝ => t) 2 ν ∧ Integrable (fun t : ℝ => t) ν ∧
      (∫ t, t ∂ν) = 0 ∧ (∫ t, t ^ 2 ∂ν) = 1 := LCAntiConc.ProjectionMoments.smoothed_map_moments hμ c hc

end LCAntiConc
