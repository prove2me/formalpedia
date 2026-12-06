-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:25:24.701165+00:00
-- url     : https://prove2.me/submissions/a1b7fcd2-5bce-4d0f-8b7d-cf449de3341a

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

/-- A measurable bounded nonnegative log-payoff stopped at a measurable
extended time is integrable when its finite evaluation is measurable.
The value assigned at infinity is zero. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (G : ℝ → ℝ) (q x K : ℝ) (hq : 0 ≤ q)
    (hG : Measurable G) (hBound : ∀ z : ℝ, 0 ≤ G z ∧ G z ≤ K)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hX : Measurable (fun ω => X ((τ ω).untopD 0) ω)) :
    Integrable (Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τ) P := by
  let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
  let R := fun ω => Real.exp (-q * (T ω : ℝ)) * G (x + X (T ω) ω)
  let A := {ω | τ ω = ⊤}
  have hA : MeasurableSet A := (measurableSet_singleton _).preimage hτ
  have hR : Measurable R := by
    apply Measurable.mul
    · exact Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp (hτ.untopD (0 : ℝ≥0))))
    · exact hG.comp (measurable_const.add hX)
  have hEq : Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τ =
      A.piecewise (fun _ => 0) R := by
    funext ω
    induction h : τ ω using WithTop.recTopCoe with
    | top => simp [Kyprianou.Ch09.B1.stoppedGain, A, h, Set.piecewise]
    | coe t =>
      have ht : τ ω ≠ ⊤ := h.trans_ne WithTop.coe_ne_top
      change _ = if τ ω = ⊤ then 0 else R ω
      rw [if_neg ht]
      simp only [Kyprianou.Ch09.B1.stoppedGain, R, T, h, WithTop.untopD_coe]
  rw [hEq]
  apply (integrable_const K).mono' (measurable_const.ite hA hR).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    by_cases h : τ ω = ⊤
    · rw [if_pos h]
      simpa using (hBound x).1.trans (hBound x).2
    · rw [if_neg h]
      have hE : Real.exp (-q * (T ω : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq)
          (NNReal.coe_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hBound _).1)]
      change Real.exp (-q * (T ω : ℝ)) * G (x + X (T ω) ω) ≤ K
      calc
        _ ≤ 1 * G (x + X (T ω) ω) := mul_le_mul_of_nonneg_right hE (hBound _).1
        _ ≤ K := by simpa only [one_mul] using (hBound (x + X (T ω) ω)).2
