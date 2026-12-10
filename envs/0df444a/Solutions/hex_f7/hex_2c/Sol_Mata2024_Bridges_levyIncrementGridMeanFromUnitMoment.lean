-- Prove2me | solution 1 for Mata2024.Bridges.levyIncrementGridMeanFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:41:28.416965+00:00
-- url     : https://prove2.me/submissions/e059ca5c-3198-4015-9c5e-cb638caafc6b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    (∀ s d : ℝ≥0, P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (M.X d)) ∧
    ∀ d : ℝ≥0, ∀ n : ℕ, (∫ ω, M.X ((n:ℝ≥0)*d) ω ∂P) =
      (n:ℝ)*(∫ ω, M.X d ω ∂P) := by
  have he (s d : ℝ≥0) : P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (M.X d) := by
    have H := (M.levy.stationary_increments s d).map_eq
    change P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (fun ω => M.X d ω-M.X 0 ω) at H
    rw [M.levy.start_zero] at H
    simpa only [sub_zero] using H
  refine ⟨he,?_⟩
  have hi (t : ℝ≥0) := Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM t
  have hm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hadd (s t : ℝ≥0) : (∫ ω, M.X (s+t) ω ∂P) = (∫ ω, M.X s ω ∂P)+(∫ ω, M.X t ω ∂P) := by
    have hu := congrArg (fun μ : Measure ℝ => ∫ z, z ∂μ) (he s t)
    have hiM : Measurable (fun ω => M.X (s+t) ω-M.X s ω) := (hm (s+t)).sub (hm s)
    rw [integral_map hiM.aemeasurable (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable,
      integral_map (hm t).aemeasurable (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable] at hu
    change (∫ ω, M.X (s+t) ω-M.X s ω ∂P) = (∫ ω, M.X t ω ∂P) at hu
    rw [integral_sub (f := M.X (s+t)) (g := M.X s) (hi _) (hi _)] at hu
    linarith
  intro d n
  induction n with
  | zero => simp [M.levy.start_zero]
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,hadd,ih]
