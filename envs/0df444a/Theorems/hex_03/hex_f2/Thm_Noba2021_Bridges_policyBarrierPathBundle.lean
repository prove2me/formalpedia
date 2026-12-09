-- Prove2me | Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
-- name    : Noba2021.Bridges.policyBarrierPathBundle
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:22:18.412642+00:00
-- url     : https://prove2.me/theorems/03f2d73f-53ff-5d94-908f-6c79daa57b8e
-- title:
--   Bundled double-barrier policy path
-- statement:
--   The benchmark cash and support axioms give Stieltjes regulators on the real time axis, with both pre-zero paths identically zero.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.policyBarrierPathBundle (Y A B : ℝ≥0 → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hA : Monotone A) (hB : Monotone B) (hA0 : 0 ≤ A 0) (hB0 : 0 ≤ B 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hband : ∀ t, Y t - A t + B t ∈ Icc 0 a)
    (hμ : pathMeasure A {t : ℝ | 0 ≤ t ∧ Y t.toNNReal - A t.toNNReal + B t.toNNReal = a}ᶜ = 0)
    (hν : pathMeasure B {t : ℝ | 0 ≤ t ∧ Y t.toNNReal - A t.toNNReal + B t.toNNReal = 0}ᶜ = 0)
    (hm : pathMeasure A ⟂ₘ pathMeasure B) :
    let y (t : ℝ) := if t < 0 then 0 else Y t.toNNReal
    ∃ U L : StieltjesFunction ℝ, (∀ t < 0, U t = 0) ∧ (∀ t < 0, L t = 0) ∧
      (∀ t : ℝ≥0, U t = A t ∧ L t = B t) ∧
      (∀ t, y t - U t + L t ∈ Icc 0 a) ∧
      U.measure {t | y t - U t + L t < a} = 0 ∧
      L.measure {t | 0 < y t - U t + L t} = 0 ∧ U.measure ⟂ₘ L.measure := by sorry
