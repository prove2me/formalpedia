-- Prove2me | solution 1 for Noba2021.proposition5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:18:14.974362+00:00
-- url     : https://prove2.me/submissions/e36d3001-bb1d-4765-95e1-44484c8f1ffc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_10.hex_96.Thm_Noba2021_verification_finite
import Theorems.hex_a2.hex_c2.Thm_Noba2021_Bridges_verificationFromFiniteHorizons
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q)
    (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d)
    (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β)
    (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0) :
    ∀ x ≥ 0, optimalValue M q β x ≤ (w x : EReal) := by
  intro x _
  refine Noba2021.Bridges.verificationFromFiniteHorizons M q β x (w x) (w 0) hq (by linarith) ?_
  exact fun π hp T => Noba2021.verification_finite P F M hM q hq β hβ w d e h h2 hs hg x π hp T
