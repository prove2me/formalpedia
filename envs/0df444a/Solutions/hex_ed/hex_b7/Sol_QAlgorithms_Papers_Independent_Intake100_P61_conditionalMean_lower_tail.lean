-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P61.conditionalMean_lower_tail
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T20:13:27.242117+00:00
-- url     : https://prove2.me/submissions/fe8c9cb4-5624-4457-aa8f-6c84fef137d4

import Definitions.hex_7c.hex_4d.Def_QAlgorithms_Papers_Independent_Intake100_P61
noncomputable section
open MeasureTheory Filter QAlgorithms.Papers.Independent.Intake100.P61
open scoped ENNReal Topology
attribute [local instance] Classical.propDecidable Classical.decEq
namespace FiberProof
local instance sf : SFinite nonnegativeVolume := by unfold nonnegativeVolume; infer_instance
variable (p : ℝ × ℝ → ℝ≥0∞) (hp : Measurable p)
def slice (s : Set (ℝ × ℝ)) (x : ℝ) := ∫⁻ y, s.indicator p (x,y) ∂nonnegativeVolume
def moment (x : ℝ) := ∫⁻ y, ENNReal.ofReal y * p (x,y) ∂nonnegativeVolume
include hp
lemma measurableSlice {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    Measurable (slice p s) := (hp.indicator hs).lintegral_prod_right'
lemma integrateSlice {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    quadrantLaw p s = ∫⁻ x, slice p s x ∂nonnegativeVolume := by
  rw [quadrantLaw,withDensity_apply _ hs,← lintegral_indicator hs,
    lintegral_prod _ (hp.indicator hs).aemeasurable]
  rfl
lemma marginalFinite [IsProbabilityMeasure (quadrantLaw p)] :
    ∀ᵐ x ∂nonnegativeVolume, firstMarginalDensity p x < ⊤ := by
  apply ae_lt_top (hp.lintegral_prod_right' (ν:=nonnegativeVolume))
  rw [← lintegral_prod _ hp.aemeasurable]
  have h : quadrantLaw p Set.univ = 1 := measure_univ
  rw [quadrantLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [h]
  exact ENNReal.one_ne_top
lemma measurableMean : Measurable (densityConditionalMean p) := by
  have m : Measurable (firstMarginalDensity p) := hp.lintegral_prod_right'
  have h : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal z.2 *
      (p z / firstMarginalDensity p z.1)) := by
    simp only [div_eq_mul_inv]
    exact measurable_snd.ennreal_ofReal.mul (hp.mul (m.comp measurable_fst).inv)
  exact Measurable.ite ((measurableSet_eq_fun m measurable_const).union
    (measurableSet_eq_fun m measurable_const)) measurable_const h.lintegral_prod_right'
lemma scaled {x : ℝ} (hx : firstMarginalDensity p x < ⊤) (h0 : firstMarginalDensity p x ≠ 0) :
    densityConditionalMean p x * firstMarginalDensity p x = moment p x := by
  have m : Measurable (fun y : ℝ => p (x,y)) := hp.comp (measurable_const.prodMk measurable_id)
  simp only [densityConditionalMean,if_neg (not_or_intro h0 hx.ne),div_eq_mul_inv,← mul_assoc]
  rw [lintegral_mul_const (f:=fun y : ℝ => ENNReal.ofReal y * p (x,y)) _ (measurable_id.ennreal_ofReal.mul m),mul_assoc,
    ENNReal.inv_mul_cancel h0 hx.ne,mul_one]
  rfl
omit hp in
lemma sliceYes (P : ℝ → Prop) (x : ℝ) (h : P x) :
    slice p {z | P z.1} x = firstMarginalDensity p x := by
  unfold slice firstMarginalDensity
  exact lintegral_congr (fun y => Set.indicator_of_mem (show (x,y) ∈ {z : ℝ × ℝ | P z.1} from h) _)
omit hp in
lemma sliceNo (P : ℝ → Prop) (x : ℝ) (h : ¬ P x) :
    slice p {z | P z.1} x = 0 := by
  unfold slice
  simp [Set.indicator,h]

lemma lowerFiber (a b delta : ℝ) (hb : 0 ≤ b) (hd : 0 < delta)
    (x : ℝ) (hx : firstMarginalDensity p x < ⊤) :
    ENNReal.ofReal delta * slice p {z | a ≤ z.1 ∧ delta ≤ b ∧
        densityConditionalMean p z.1 ≤ ENNReal.ofReal (b-delta)} x ≤
    ENNReal.ofReal b * slice p {z | a ≤ z.1 ∧ z.2 ≤ b} x := by
  let P := fun t => a ≤ t ∧ delta ≤ b ∧ densityConditionalMean p t ≤ ENNReal.ofReal (b-delta)
  by_cases h : P x
  · rw [sliceYes p P x h]
    by_cases h0 : firstMarginalDensity p x = 0
    · rw [h0,mul_zero]; exact bot_le
    let m := firstMarginalDensity p x
    have hm : moment p x ≤ ENNReal.ofReal (b-delta) * m := by
      rw [← scaled p hp hx h0]
      exact mul_le_mul_left h.2.2 _
    have fin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=b-delta)) hx.ne
    apply ENNReal.le_of_add_le_add_left fin
    rw [← add_mul,← ENNReal.ofReal_add (sub_nonneg.mpr h.2.1) hd.le,sub_add_cancel]
    refine le_trans ?_ (add_le_add_left hm _)
    let s := {z : ℝ × ℝ | a ≤ z.1 ∧ z.2 ≤ b}
    have mf : Measurable (fun y : ℝ => ENNReal.ofReal y * p (x,y)) :=
      measurable_id.ennreal_ofReal.mul (hp.comp (measurable_const.prodMk measurable_id))
    change ENNReal.ofReal b * (∫⁻ y, p (x,y) ∂nonnegativeVolume) ≤
      (∫⁻ y, ENNReal.ofReal y * p (x,y) ∂nonnegativeVolume) +
        ENNReal.ofReal b * (∫⁻ y, s.indicator p (x,y) ∂nonnegativeVolume)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' (ENNReal.ofReal b)
      (fun y => s.indicator p (x,y)) ENNReal.ofReal_ne_top,← lintegral_add_left mf]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases e : y ≤ b
    · rw [Set.indicator_of_mem (show (x,y) ∈ s from ⟨h.1,e⟩)]
      exact le_add_self
    · exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_not_ge e)) _) le_self_add
  · rw [sliceNo p P x h,mul_zero]; exact bot_le

lemma lowerBound [IsProbabilityMeasure (quadrantLaw p)] (a b delta : ℝ) (hb : 0 ≤ b)
    (hd : 0 < delta) :
    ENNReal.ofReal delta * quadrantLaw p {z | a ≤ z.1 ∧ delta ≤ b ∧
        densityConditionalMean p z.1 ≤ ENNReal.ofReal (b-delta)} ≤
    ENNReal.ofReal b * quadrantLaw p {z | a ≤ z.1 ∧ z.2 ≤ b} := by
  have ms : MeasurableSet {z : ℝ × ℝ | a ≤ z.1 ∧ delta ≤ b ∧
      densityConditionalMean p z.1 ≤ ENNReal.ofReal (b-delta)} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le (measurable_const : Measurable (fun _ : ℝ × ℝ => delta)) (measurable_const : Measurable (fun _ : ℝ × ℝ => b))).inter
      (measurableSet_le ((measurableMean p hp).comp measurable_fst) measurable_const))
  have mt : MeasurableSet {z : ℝ × ℝ | a ≤ z.1 ∧ z.2 ≤ b} :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_snd measurable_const)
  rw [integrateSlice p hp ms,integrateSlice p hp mt,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((marginalFinite p hp).mono (fun x hx => lowerFiber p hp a b delta hb hd x hx))

end FiberProof
open FiberProof

theorem solution
    (p : ℝ × ℝ → ℝ≥0∞) (hp : Measurable p) [IsProbabilityMeasure (quadrantLaw p)]
    (a b delta : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hdelta : 0 < delta)
    (eta : ℝ≥0∞) (htail : quadrantLaw p {v | a ≤ v.1 ∧ v.2 ≤ b} ≤ eta) :
    quadrantLaw p {v | a ≤ v.1 ∧ delta ≤ b ∧
      densityConditionalMean p v.1 ≤ ENNReal.ofReal (b - delta)} ≤
      ENNReal.ofReal b * eta / ENNReal.ofReal delta := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hdelta).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact (lowerBound p hp a b delta hb hdelta).trans (mul_le_mul_right htail _)

end
