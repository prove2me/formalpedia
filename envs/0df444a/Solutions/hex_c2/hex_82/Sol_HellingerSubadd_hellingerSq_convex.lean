-- Prove2me | solution 1 for HellingerSubadd.hellingerSq_convex
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:39:15.218021+00:00
-- url     : https://prove2.me/submissions/8efd2307-49a7-4938-9d35-59dabf06bb64

import Mathlib
import Definitions.hex_b5.hex_fe.Def_HellingerSubadd_hellingerSq

open MeasureTheory
open scoped ENNReal

private noncomputable def amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) (x : α) : ℝ :=
  Real.sqrt (μ.rnDeriv τ x).toReal

private theorem meas_amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) :
    Measurable (amp μ τ) :=
  (Measure.measurable_rnDeriv μ τ).ennreal_toReal.sqrt

private theorem hellingerSq_dom {α : Type*} [MeasurableSpace α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (h : μ + ν ≪ τ) :
    HellingerSubadd.hellingerSq μ ν =
      ∫⁻ x, ENNReal.ofReal ((amp μ τ x - amp ν τ x) ^ 2) ∂τ := by
  let σ := μ + ν
  have hμ : μ ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let f : α → ℝ≥0∞ := fun x => ENNReal.ofReal ((amp μ σ x - amp ν σ x) ^ 2)
  have hf : Measurable f := ((meas_amp μ σ).sub (meas_amp ν σ) |>.pow_const 2).ennreal_ofReal
  change (∫⁻ x, f x ∂σ) = _
  rw [← lintegral_rnDeriv_mul h hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := τ) hμ, Measure.rnDeriv_mul_rnDeriv (κ := τ) hν,
    Measure.rnDeriv_ne_top σ τ] with x hx hy hz
  change μ.rnDeriv σ x * σ.rnDeriv τ x = μ.rnDeriv τ x at hx
  change ν.rnDeriv σ x * σ.rnDeriv τ x = ν.rnDeriv τ x at hy
  dsimp [f, amp]
  rw [← hx, ← hy, ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  calc
    _ = ENNReal.ofReal ((σ.rnDeriv τ x).toReal *
        (Real.sqrt (μ.rnDeriv σ x).toReal - Real.sqrt (ν.rnDeriv σ x).toReal) ^ 2) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz]
    _ = _ := by
      congr 1
      rw [← sub_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      ring

private theorem weighted_sq_distance_le (a b c d u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt (u*a+v*b)-Real.sqrt (u*c+v*d))^2 ≤
      u*(Real.sqrt a-Real.sqrt c)^2+v*(Real.sqrt b-Real.sqrt d)^2 := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  let z := Real.sqrt c
  let w := Real.sqrt d
  let A := Real.sqrt (u*a+v*b)
  let B := Real.sqrt (u*c+v*d)
  change (A-B)^2 ≤ u*(x-z)^2+v*(y-w)^2
  have hx : x^2 = a := Real.sq_sqrt ha
  have hy : y^2 = b := Real.sq_sqrt hb
  have hz : z^2 = c := Real.sq_sqrt hc
  have hw : w^2 = d := Real.sq_sqrt hd
  have hA : A^2 = u*a+v*b := Real.sq_sqrt (by positivity)
  have hB : B^2 = u*c+v*d := Real.sq_sqrt (by positivity)
  have hcs : u*x*z+v*y*w ≤ A*B := by
    refine le_of_sq_le_sq ?_ (by dsimp [A, B]; positivity)
    calc
      (u*x*z+v*y*w)^2 ≤ (u*x^2+v*y^2)*(u*z^2+v*w^2) := by
        have h := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x*w-y*z))
        nlinarith only [h]
      _ = (A*B)^2 := by rw [hx,hy,hz,hw,mul_pow,hA,hB]
  calc
    (A-B)^2 = (u*a+v*b)+(u*c+v*d)-2*(A*B) := by
      calc
        _ = A^2+B^2-2*(A*B) := by ring
        _ = _ := by rw [hA,hB]
    _ ≤ (u*a+v*b)+(u*c+v*d)-2*(u*x*z+v*y*w) := by linarith only [hcs]
    _ = u*(x-z)^2+v*(y-w)^2 := by
      calc
        _ = u*(x^2+z^2-2*x*z)+v*(y^2+w^2-2*y*w) := by rw [hx,hy,hz,hw]; ring
        _ = _ := by ring

private theorem mix_density {α : Type*} [MeasurableSpace α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᵐ x ∂τ, (((ENNReal.ofReal u • μ + ENNReal.ofReal v • ν).rnDeriv τ x).toReal) =
      u*(μ.rnDeriv τ x).toReal + v*(ν.rnDeriv τ x).toReal := by
  let M := ENNReal.ofReal u • μ
  let N := ENNReal.ofReal v • ν
  let : IsFiniteMeasure M := μ.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure N := ν.smul_finite ENNReal.ofReal_ne_top
  filter_upwards [Measure.rnDeriv_add M N τ, Measure.rnDeriv_smul_left_of_ne_top μ τ
    (r := ENNReal.ofReal u) ENNReal.ofReal_ne_top, Measure.rnDeriv_smul_left_of_ne_top ν τ
    (r := ENNReal.ofReal v) ENNReal.ofReal_ne_top, Measure.rnDeriv_ne_top μ τ,
    Measure.rnDeriv_ne_top ν τ] with x hs hμ hν hx hy
  change (M+N).rnDeriv τ x = M.rnDeriv τ x + N.rnDeriv τ x at hs
  change M.rnDeriv τ x = ENNReal.ofReal u * μ.rnDeriv τ x at hμ
  change N.rnDeriv τ x = ENNReal.ofReal v * ν.rnDeriv τ x at hν
  change ((M+N).rnDeriv τ x).toReal = _
  rw [hs, hμ, hν, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]

theorem solution {α : Type*} [MeasurableSpace α] (μ₁ μ₂ ν₁ ν₂ : Measure α)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HellingerSubadd.hellingerSq (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂)
        (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂)
      ≤ ENNReal.ofReal (1 - t) * HellingerSubadd.hellingerSq μ₁ ν₁
          + ENNReal.ofReal t * HellingerSubadd.hellingerSq μ₂ ν₂ := by
  let τ := (μ₁ + μ₂) + (ν₁ + ν₂)
  let u := 1 - t
  have hu : 0 ≤ u := sub_nonneg.mpr ht1
  let M₁ := ENNReal.ofReal u • μ₁
  let M₂ := ENNReal.ofReal t • μ₂
  let N₁ := ENNReal.ofReal u • ν₁
  let N₂ := ENNReal.ofReal t • ν₂
  let : IsFiniteMeasure M₁ := μ₁.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure M₂ := μ₂.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure N₁ := ν₁.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure N₂ := ν₂.smul_finite ENNReal.ofReal_ne_top
  have hμ₁ : μ₁ ≪ τ := (Measure.le_add_right (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hμ₂ : μ₂ ≪ τ := (Measure.le_add_right (Measure.le_add_left le_rfl)).absolutelyContinuous
  have hν₁ : ν₁ ≪ τ := (Measure.le_add_left (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hν₂ : ν₂ ≪ τ := (Measure.le_add_left (Measure.le_add_left le_rfl)).absolutelyContinuous
  let mixM := M₁ + M₂
  let mixN := N₁ + N₂
  have hm : mixM ≪ τ := (hμ₁.smul_left _).add_left (hμ₂.smul_left _)
  have hn : mixN ≪ τ := (hν₁.smul_left _).add_left (hν₂.smul_left _)
  change HellingerSubadd.hellingerSq mixM mixN ≤ _
  rw [hellingerSq_dom mixM mixN τ (hm.add_left hn), hellingerSq_dom μ₁ ν₁ τ (hμ₁.add_left hν₁),
    hellingerSq_dom μ₂ ν₂ τ (hμ₂.add_left hν₂)]
  let g (μ ν : Measure α) : α → ℝ≥0∞ := fun x => ENNReal.ofReal ((amp μ τ x - amp ν τ x)^2)
  have hg (μ ν : Measure α) : Measurable (g μ ν) :=
    ((meas_amp μ τ).sub (meas_amp ν τ) |>.pow_const 2).ennreal_ofReal
  change (∫⁻ x, g mixM mixN x ∂τ) ≤ ENNReal.ofReal u * (∫⁻ x, g μ₁ ν₁ x ∂τ) +
      ENNReal.ofReal t * (∫⁻ x, g μ₂ ν₂ x ∂τ)
  rw [← lintegral_const_mul _ (hg μ₁ ν₁), ← lintegral_const_mul _ (hg μ₂ ν₂),
    ← lintegral_add_left ((hg μ₁ ν₁).const_mul _) ]
  apply lintegral_mono_ae
  filter_upwards [mix_density μ₁ μ₂ τ u t hu ht0, mix_density ν₁ ν₂ τ u t hu ht0] with x hx hy
  change (mixM.rnDeriv τ x).toReal = _ at hx
  change (mixN.rnDeriv τ x).toReal = _ at hy
  dsimp [g, amp]
  rw [hx, hy, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (weighted_sq_distance_le _ _ _ _ u t ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hu ht0)
#print axioms solution
