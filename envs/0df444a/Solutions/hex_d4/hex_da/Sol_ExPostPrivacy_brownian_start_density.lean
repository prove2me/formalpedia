-- Prove2me | solution 1 for ExPostPrivacy.brownian_start_density
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:06:34.511023+00:00
-- url     : https://prove2.me/submissions/ab877334-6390-44f9-b76d-a6098cd6ceb5

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem vectorPDF {d : ℕ} (s : ℝ≥0) (hs : 0 < s) (a : Vec d) :
    Measure.pi (fun i => gaussianReal (a i) s) =
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity
        (fun x => ENNReal.ofReal (normalAt a s x)) := by
  have hprod (x : Vec d) : normalAt a s x = ∏ i, gaussianPDFReal (a i) s (x i) := by
    simp only [normalAt, gaussianPDFReal, square, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib, Pi.sub_apply]
  apply Measure.pi_eq
  intro S hS
  simp_rw [hprod, withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi,
    gaussianReal_apply_eq_integral _ hs.ne']
  have hi (i : Fin d) : Integrable (gaussianPDFReal (a i) s) (volume.restrict (S i)) :=
    (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
     (ae_of_all _ (fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)),
     integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

private theorem standard_scale {d : ℕ} (s : ℝ≥0) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun z => Real.sqrt (s : ℝ) • z) =
    Measure.pi (fun _ : Fin d => gaussianReal 0 s) := by
  let f := fun (_ : Fin d) (x : ℝ) => Real.sqrt (s : ℝ) * x
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (f := f) (fun i => (show Measurable (f i) by unfold f; fun_prop).aemeasurable)]
  congr 1
  funext i
  simp [f, gaussianReal_map_const_mul]

private theorem standard_shift {d : ℕ} (s : ℝ≥0) (a : Vec d) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 s)).map (fun z => a + z) =
    Measure.pi (fun i => gaussianReal (a i) s) := by
  let f := fun (i : Fin d) (x : ℝ) => a i + x
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 s)).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (f := f) (fun i => (show Measurable (f i) by unfold f; fun_prop).aemeasurable)]
  congr 1
  funext i
  simp [f, gaussianReal_map_const_add]

private theorem normal_M {d : ℕ} (a : Vec d) (s : ℝ) :
    Measurable (normalAt a s) := by
  unfold normalAt square
  fun_prop

private theorem normal_pos {d : ℕ} (a : Vec d) (s : ℝ) (hs : 0 < s) (x : Vec d) :
    0 < normalAt a s x := by
  unfold normalAt
  positivity

theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (s : ℝ≥0)
    (hs : 0 < s) (a : Vec d) :
    let γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    μ.map (fun w => a + B s w) = (γ.map (fun z => Real.sqrt (s : ℝ) • z)).withDensity
      (fun x => ENNReal.ofReal (normalAt a s x / normalAt 0 s x)) := by
  dsimp only
  have hb : Measurable (B s) := hB.2.1.comp (measurable_const.prodMk measurable_id)
  have hi : iIndepFun (fun i w => B s w i) μ :=
    hB.2.2.2.comp (fun _ (z : ℝ≥0 → ℝ) => z s) (fun _ => measurable_pi_apply s)
  have he : μ.map (B s) = Measure.pi (fun _ : Fin d => gaussianReal 0 s) := by
    have e := hi.map_fun_eq_pi_map (fun i => ((measurable_pi_apply i).comp hb).aemeasurable)
    refine Eq.trans e ?_
    congr 1
    funext i
    exact ((hB.2.2.1 i).hasLaw_eval s).map_eq
  have hh : μ.map (fun w => a + B s w) = (μ.map (B s)).map (fun z => a + z) := by
    rw [Measure.map_map (by fun_prop) hb]
    rfl
  have hr : Measurable (fun x => ENNReal.ofReal (normalAt a s x / normalAt 0 s x)) :=
    ((normal_M a s).div (normal_M 0 s)).ennreal_ofReal
  rw [hh,he,standard_shift,standard_scale,vectorPDF s hs,vectorPDF s hs,
    ← withDensity_mul _ (normal_M _ _).ennreal_ofReal hr]
  congr 1
  funext x
  have hpos := normal_pos (0 : Vec d) s (NNReal.coe_pos.mpr hs) x
  rw [Pi.mul_apply]
  change _ = ENNReal.ofReal (normalAt 0 s x) * ENNReal.ofReal (normalAt a s x / normalAt 0 s x)
  rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
