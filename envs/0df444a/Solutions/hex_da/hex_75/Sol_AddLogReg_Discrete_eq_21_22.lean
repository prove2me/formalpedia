-- Prove2me | solution 1 for AddLogReg.Discrete.eq_21_22
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:38:06.9931+00:00
-- url     : https://prove2.me/submissions/cf1e06d9-562f-4a60-a3eb-8813873a651c

import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_98.hex_63.Def_AddLogReg_Discrete_Setting

open MeasureTheory ProbabilityTheory

open AddLogReg.Discrete AddLogReg.ExpCrit

private noncomputable def weight {X : Type*} (F : X → ℝ) (z : X × Bool) : ℝ :=
  Real.exp (-(sgn z.2 * F z.1))

private theorem splitMass {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (a b : ℝ) :
    let D := ∫ z, weight F z ∂ν
    let g := fun z : X × Bool => weight F z * (if sgn z.2 = f z.1 then a else b)
    Integrable g ν ∧ (∫ z, g z ∂ν) = D * ((1 - err ν F f) * a + err ν F f * b) ∧
      0 < D := by
  classical
  intro D g
  have hm : Measurable (fun z : X × Bool => sgn z.2) :=
    (show Measurable sgn from measurable_of_finite _).comp measurable_snd
  have hw : Integrable (weight F) ν := by
    refine ⟨(Real.measurable_exp.comp (hm.mul (hF.comp measurable_fst)).neg).aestronglyMeasurable, ?_⟩
    unfold weight
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))]
    exact hJ
  have hd : 0 < D := integral_exp_pos hw
  let miss := {z : X × Bool | sgn z.2 ≠ f z.1}
  have hmiss : MeasurableSet miss := (measurableSet_eq_fun hm (hf.comp measurable_fst)).compl
  let v := miss.indicator (weight F)
  have hv : Integrable v ν := hw.indicator hmiss
  have he : err ν F f = (∫ z, v z ∂ν) / D := by
    unfold err wExp
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : sgn z.2 = f z.1 <;> simp [v, miss, h, weight]
  have hg : g = fun z => a * weight F z + (b - a) * v z := by
    funext z
    by_cases h : sgn z.2 = f z.1 <;> simp [g, v, miss, h] <;> ring
  rw [hg]
  refine ⟨(hw.const_mul a).add (hv.const_mul (b - a)), ?_, hd⟩
  rw [integral_add (hw.const_mul a) (hv.const_mul (b-a)), integral_const_mul, integral_const_mul, he]
  change a * D + _ = _
  field_simp [hd.ne']
  ring

private theorem weightedSplit {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (a b : ℝ) :
    wExp ν F (fun x y => if sgn y = f x then a else b) =
      (1 - err ν F f) * a + err ν F f * b := by
  obtain ⟨_, h, hd⟩ := splitMass ν F hF hJ f hf a b
  unfold wExp
  change (∫ z, weight F z * _ ∂ν) / (∫ z, weight F z ∂ν) = _
  rw [h, mul_div_cancel_left₀ _ hd.ne']

private theorem labelCases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

private theorem labelExp (c y s : ℝ) (hy : y = 1 ∨ y = -1) (hs : s = 1 ∨ s = -1) :
    Real.exp (-(c*y*s)) = (if y = s then Real.exp (-c) else Real.exp c) ∧
      y*s*Real.exp (-(c*y*s)) = (if y = s then Real.exp (-c) else -Real.exp c) := by
  rcases hy with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

private theorem balance (e : ℝ) (he0 : 0 < e) (he1 : e < 1) :
    1 - e = e * Real.exp (lineSearchCoeff e) ^ 2 := by
  have h : Real.exp (lineSearchCoeff e) ^ 2 = (1-e)/e := by
    rw [← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * lineSearchCoeff e = Real.log ((1-e)/e) by unfold lineSearchCoeff; push_cast; ring]
    exact Real.exp_log (div_pos (sub_pos.mpr he1) he0)
  rw [h]
  field_simp

theorem solution {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : AddLogReg.ExpCrit.J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (hpm : IsPMOne f) :
    (∀ c : ℝ, HasDerivAt (fun c' : ℝ => (AddLogReg.ExpCrit.J ν (F + c' • f)).toReal)
      (-∫ z, Real.exp (-(AddLogReg.ExpCrit.sgn z.2 * (F z.1 + c * f z.1))) * (AddLogReg.ExpCrit.sgn z.2 * f z.1) ∂ν) c) ∧
    (0 < err ν F f → err ν F f < 1 →
      (∫ z, Real.exp (-(AddLogReg.ExpCrit.sgn z.2 * (F z.1 + lineSearchCoeff (err ν F f) * f z.1))) *
          (AddLogReg.ExpCrit.sgn z.2 * f z.1) ∂ν) = 0 ∧
      wExp ν F (fun x b => AddLogReg.ExpCrit.sgn b * f x *
          Real.exp (-(lineSearchCoeff (err ν F f) * AddLogReg.ExpCrit.sgn b * f x))) = 0) := by
  let e := err ν F f
  let D := ∫ z, weight F z ∂ν
  let L (c : ℝ) := (1-e) * Real.exp (-c) + e * Real.exp c
  let S (c : ℝ) := (1-e) * Real.exp (-c) + e * (-Real.exp c)
  let u (c : ℝ) (z : X × Bool) := Real.exp (-(sgn z.2 * (F z.1 + c * f z.1)))
  have factor (c : ℝ) (z : X × Bool) : u c z = weight F z * Real.exp (-(c * sgn z.2 * f z.1)) := by
    unfold u weight
    rw [← Real.exp_add]
    congr 1
    ring
  have hJt : (fun c : ℝ => (J ν (F + c • f)).toReal) = fun c => D * L c := by
    funext c
    have hu : u c = fun z => weight F z * (if sgn z.2 = f z.1 then Real.exp (-c) else Real.exp c) := by
      funext z
      rw [factor, (labelExp c _ _ (labelCases z.2) (hpm z.1)).1]
    obtain ⟨hi, hv, _⟩ := splitMass ν F hF hJ f hf (Real.exp (-c)) (Real.exp c)
    rw [← hu] at hi hv
    change (∫⁻ z, ENNReal.ofReal (u c z) ∂ν).toReal = _
    rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le)) hi.aestronglyMeasurable]
    exact hv
  have hscore (c : ℝ) : (∫ z, u c z * (sgn z.2 * f z.1) ∂ν) = D * S c := by
    have hu : (fun z : X × Bool => u c z * (sgn z.2 * f z.1)) =
        fun z => weight F z * (if sgn z.2 = f z.1 then Real.exp (-c) else -Real.exp c) := by
      funext z
      rw [factor, ← (labelExp c _ _ (labelCases z.2) (hpm z.1)).2]
      ring
    rw [hu]
    exact (splitMass ν F hF hJ f hf _ _).2.1
  constructor
  · intro c
    rw [hJt]
    change HasDerivAt (fun t => D * L t) (-(∫ z, u c z * (sgn z.2 * f z.1) ∂ν)) c
    rw [hscore]
    have hm : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-c) * (-1)) c :=
      ((hasDerivAt_id c).neg).exp
    have hp := Real.hasDerivAt_exp c
    apply (((hm.const_mul (1-e)).add (hp.const_mul e)).const_mul D).congr_deriv
    unfold S
    ring
  · intro he0 he1
    let c := lineSearchCoeff e
    have hz : S c = 0 := by
      unfold S
      rw [balance e he0 he1, Real.exp_neg]
      change e * Real.exp c ^ 2 * (Real.exp c)⁻¹ + e * (-Real.exp c) = 0
      field_simp
      ring
    constructor
    · change (∫ z, u c z * (sgn z.2 * f z.1) ∂ν) = 0
      rw [hscore, hz, mul_zero]
    · have hu : (fun x y => sgn y * f x * Real.exp (-(c * sgn y * f x))) =
          fun x y => if sgn y = f x then Real.exp (-c) else -Real.exp c :=
        funext fun x => funext fun y => (labelExp c _ _ (labelCases y) (hpm x)).2
      change wExp ν F (fun x y => sgn y * f x * Real.exp (-(c * sgn y * f x))) = 0
      rw [hu, weightedSplit ν F hF hJ f hf]
      exact hz
