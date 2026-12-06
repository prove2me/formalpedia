-- Prove2me | Theorems.hex_27.hex_15.Thm_Kyprianou_Ch09_B1_sourceRussianGameSettlementAndOrderV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameSettlementAndOrderV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:57:06.384147+00:00
-- url     : https://prove2.me/theorems/2715ff0a-91b0-5406-a628-946608d38cc0
-- title:
--   Exact Russian Dynkin settlement and the game value from opponent bounds
-- statement:
--   Given the two one-opponent comparison inequalities, the exact lower Russian value and saddle follow. At a finite minimum of the two stops, the genuine payoff has an integrable lower reward plus the strictly preceding writer penalty when the stopped state is measurable and the lower reward is integrable.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

theorem Kyprianou.Ch09.B1.sourceRussianGameSettlementAndOrderV1 :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x δ v : ℝ) (τs σs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleStop F τs) (hσs : AdmissibleStop F σs) (hv : 0 ≤ v)
    (hU : ∀ τ, AdmissibleStop F τ → ∫ w, russianGameGain X q x δ τ σs w ∂P ≤ v)
    (hL : ∀ σ, AdmissibleStop F σ → v ≤ ∫ w, russianGameGain X q x δ τs σ w ∂P),
    russianGameValue P F X q x δ = v ∧ RussianGameSaddle P F X q x δ τs σs) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (q x δ : ℝ) (hδ : 0 ≤ δ) (τ σ : Ω → WithTop ℝ≥0)
    (hτ : AdmissibleStop F τ) (hσ : AdmissibleStop F σ),
    let ρ := fun w => min (τ w) (σ w)
    let T := fun w => (ρ w).untopD (0 : ℝ≥0)
    let M := fun w => max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)
    let Y := fun w => M w - X (T w) w
    let A := fun w => Real.exp (-q * (T w : ℝ) + X (T w) w)
    (∀ᵐ w ∂P, ρ w ≠ ⊤) →
    Measurable (fun w => X (T w) w) →
    (∀ᵐ w ∂P, 0 ≤ Y w) →
    Integrable (russianGain X q x ρ) P →
    Integrable (russianGameGain X q x δ τ σ) P ∧
      ∀ᵐ w ∂P, russianGameGain X q x δ τ σ w =
        A w * (Real.exp (Y w) + if τ w ≤ σ w then 0 else δ)) := by sorry
