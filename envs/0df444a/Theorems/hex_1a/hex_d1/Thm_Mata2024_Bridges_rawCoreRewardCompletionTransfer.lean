-- Prove2me | Theorems.hex_1a.hex_d1.Thm_Mata2024_Bridges_rawCoreRewardCompletionTransfer
-- name    : Mata2024.Bridges.rawCoreRewardCompletionTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:29:35.21717+00:00
-- url     : https://prove2.me/theorems/1ad1e40a-f528-58c8-bdc4-624128d2398a
-- title:
--   RawCoreRewardCompletionTransfer
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ed.hex_e5.Thm_Noba2021_Bridges_measurableIntegralCompletion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false


private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem Mata2024.Bridges.rawCoreRewardCompletionTransfer {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0→Ω→ℝ) (hX : ∀ t,Measurable (X t))
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P.completion F)
    (hL : ∀ᵐ ω ∂P.completion, ∀ t,L.X t ω=X t ω)
    (b q x : ℝ) (f : ℝ→ℝ) (dual : Bool) (G : ℝ×(ℝ≥0→ℝ)→ℝ) (hmG : Measurable G)
    (hG : ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0) :
    let V (t : ℝ≥0) (ω : Ω) := if dual then -L.X t ω else L.X t ω
    let Y (t : ℝ≥0) (ω : Ω) := b-(max (b-x) (LevyExtrema.SBA.runSup (fun s => V s ω) t)-V t ω)
    (∫ ω,G (x,fun t => if dual then -X t ω else X t ω) ∂P) =
      ∫ ω, ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<strictBelow Y 0 ω
        then Real.exp (-q*t)*f (Y t.toNNReal ω) else 0 ∂volume ∂P.completion := by sorry
