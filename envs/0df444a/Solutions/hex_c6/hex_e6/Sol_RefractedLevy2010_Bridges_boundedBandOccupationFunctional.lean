-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundedBandOccupationFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:15:33.220044+00:00
-- url     : https://prove2.me/submissions/4c4048fe-6fd1-4073-8d2a-53bb76bae798

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e3.hex_83.Thm_RefractedLevy2010_Bridges_jointCadlagEvaluation
import Theorems.hex_80.hex_ba.Thm_RefractedLevy2010_Bridges_rationalEntranceFunctional
import Theorems.hex_d4.hex_a7.Thm_RefractedLevy2010_Bridges_inclusiveEntranceClock
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution (q a l : ℝ) (hq : 0 < q) (B : Set ℝ) (hB : MeasurableSet B) :
    ∃ (C : ℝ) (G : (ℝ≥0 → ℝ) → ℝ), 0 < C ∧ Measurable G ∧
      (∀ f, 0 ≤ G f ∧ G f ≤ 1) ∧
      ∀ (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
      let U : ℝ≥0 → Unit → ℝ := fun t _ => f t
      let K := min (lower U l ()) (upper U a ())
      (∫⁻ t in Ioi (0 : ℝ), if f t.toNNReal ∈ B ∧ ENNReal.ofReal t < K then
        ENNReal.ofReal (Real.exp (-q*t)) else 0) = ENNReal.ofReal (C * G f) := by
  obtain ⟨E,hE,hER⟩ := Bridges.jointCadlagEvaluation
  obtain ⟨hL,hLR⟩ := Bridges.rationalEntranceFunctional (Iio l) isOpen_Iio
  obtain ⟨hH,hHR⟩ := Bridges.rationalEntranceFunctional (Ioi a) isOpen_Ioi
  let C₀ (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  let D (f : ℝ≥0 → ℝ) (t : ℝ) :=
    if E (t.toNNReal,f) ∈ B ∧ ENNReal.ofReal t <
      min (⨅ r : ℚ, if 0 + f ((r : ℝ).toNNReal) ∈ Iio l then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤)
      (⨅ r : ℚ, if 0 + f ((r : ℝ).toNNReal) ∈ Ioi a then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤)
    then C₀ t else 0
  let μ := volume.restrict (Ioi (0 : ℝ))
  let C₁ := ∫⁻ t, C₀ t ∂μ
  let C := C₁.toReal+1
  let G (f : ℝ≥0 → ℝ) := (∫⁻ t,D f t ∂μ).toReal / C
  have hC₁ : C₁ ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (f := fun t : ℝ => Real.exp (-q*t))
      (by fun_prop) (Eventually.of_forall (fun t => (Real.exp_pos _).le))).2
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCm (f : ℝ≥0 → ℝ) : (∫⁻ t,D f t ∂μ) ≤ C₁ :=
    lintegral_mono (fun t => by dsimp only [D]; split <;> simp)
  have hDtop (f : ℝ≥0 → ℝ) : (∫⁻ t,D f t ∂μ) ≠ ∞ :=
    ((hCm f).trans_lt (lt_top_iff_ne_top.mpr hC₁)).ne
  have hD : Measurable (fun z : (ℝ≥0 → ℝ) × ℝ => D z.1 z.2) := by
    have hEval := hE.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    have hCond₁ := hB.preimage hEval
    have hL' := hL.comp ((measurable_const : Measurable (fun _ : (ℝ≥0 → ℝ) × ℝ => (0 : ℝ))).prodMk measurable_fst)
    have hH' := hH.comp ((measurable_const : Measurable (fun _ : (ℝ≥0 → ℝ) × ℝ => (0 : ℝ))).prodMk measurable_fst)
    exact ((by fun_prop : Measurable C₀).comp measurable_snd).ite
      (hCond₁.inter (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hL'.min hH')))
      measurable_const
  refine ⟨C,G,hC, (hD.lintegral_prod_right'.ennreal_toReal).div_const C,
    fun f => ⟨div_nonneg ENNReal.toReal_nonneg hC.le,?_⟩,?_⟩
  · exact (div_le_one hC).2 ((ENNReal.toReal_mono hC₁ (hCm f)).trans (le_add_of_nonneg_right zero_le_one))
  · intro f hf U K
    have h1 := hLR 0 f hf
    have h2 := hHR 0 f hf
    have hKL := Bridges.inclusiveEntranceClock f (Iio l) isOpen_Iio (hf 0)
    have hKH := Bridges.inclusiveEntranceClock f (Ioi a) isOpen_Ioi (hf 0)
    have hhL : (⨅ r : ℚ, if 0 + f ((r : ℝ).toNNReal) ∈ Iio l then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤) = lower U l () := by
      exact h1.trans (by simpa only [zero_add,lower,U,mem_Iio] using hKL.symm)
    have hhH : (⨅ r : ℚ, if 0 + f ((r : ℝ).toNNReal) ∈ Ioi a then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤) = upper U a () := by
      exact h2.trans (by simpa only [zero_add,upper,U,mem_Ioi] using hKH.symm)
    have hCE : C*G f = (∫⁻ t, D f t ∂μ).toReal := by
      dsimp only [G]
      field_simp [hC.ne']
    rw [hCE,ENNReal.ofReal_toReal (hDtop f)]
    apply lintegral_congr
    intro t
    simp only [D,hER f hf,hhL,hhH,C₀,K]
