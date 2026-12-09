-- Prove2me | Theorems.hex_10.hex_96.Thm_Noba2021_verification_finite
-- name    : Noba2021.verification_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:36:58.104741+00:00
-- url     : https://prove2.me/theorems/10965828-72c6-5910-b6cb-dd2d5787e498
-- title:
--   Appendix B: finite-horizon verification bound
-- statement:
--   Every admissible policy satisfies the finite-horizon expected discounted net payment upper bound, including the lower bound on the discounted continuation value given by the test function at zero.
-- source:
--   Noba (2021), arXiv:1908.05906, Appendix B, equation (B.5).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem verification_finite {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d) (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β) (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0) (x : ℝ) (π : Policy Ω) (hp : Admissible M q x π) (T : ℝ≥0) :
  let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.L s ω)) ∂P;
    let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.R s ω)) ∂P;
    (L : EReal) - (β : EReal)*(R : EReal) + ((Real.exp (-q*(T : ℝ))*w 0 : ℝ) : EReal) ≤ (w x : EReal) := by
  sorry

end Noba2021
