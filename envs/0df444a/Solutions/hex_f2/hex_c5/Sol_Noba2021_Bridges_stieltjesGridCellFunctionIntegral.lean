-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesGridCellFunctionIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:26:09.998707+00:00
-- url     : https://prove2.me/submissions/a500e2b0-84cb-4a2c-b402-507bd4923572

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) (g : ℕ → ℝ) :
    let Cell (i : ℕ) := Ioc (t i:ℝ) (t (i+1):ℝ)
    let step (s : ℝ) := ∑ i ∈ Finset.range N, (Cell i).indicator (fun _ => g i) s
    Integrable step (pathMeasure A) ∧
    (∫ s, step s ∂pathMeasure A) =
      ∑ i ∈ Finset.range N, g i*(A (t (i+1))-A (t i)) := by
  dsimp only
  let Cell (i : ℕ) := Ioc (t i:ℝ) (t (i+1):ℝ)
  let μ := pathMeasure A
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hC (i : ℕ) : μ (Cell i)=ENNReal.ofReal (A (t (i+1))-A (t i)) := by
    change pathMeasure A (Ioc (t i:ℝ) (t (i+1):ℝ))=_
    rw [← hμ,B.measure_Ioc,hBA,hBA]
  have hNI (i : ℕ) : Integrable ((Cell i).indicator (fun _ => g i)) μ :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [hC]; exact ENNReal.ofReal_ne_top))
  have hSum : Integrable (fun s => ∑ i ∈ Finset.range N, (Cell i).indicator (fun _ => g i) s) μ :=
    integrable_finset_sum _ (fun i _ => hNI i)
  refine ⟨hSum,?_⟩
  rw [integral_finset_sum _ (fun i _ => hNI i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_indicator measurableSet_Ioc,integral_const,measureReal_restrict_apply_univ,measureReal_def,hC,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hm (ht (Nat.le_succ i)))),smul_eq_mul,mul_comm]
