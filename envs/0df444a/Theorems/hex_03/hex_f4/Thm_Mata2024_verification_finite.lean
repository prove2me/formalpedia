-- Prove2me | Theorems.hex_03.hex_f4.Thm_Mata2024_verification_finite
-- name    : Mata2024.verification_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:19:29.684643+00:00
-- url     : https://prove2.me/theorems/03f41d8f-eb25-58ce-bf9e-416cff0598a6
-- title:
--   Support: finite-horizon verification with running reward
-- statement:
--   Under the verification conditions every admissible policy satisfies the finite-horizon upper bound for expected dividends less injections plus discounted running reward and the lower bound on discounted continuation at zero.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.2; Noba (2021), Appendix B.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem verification_finite {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (f d e : ℝ → ℝ) (hf : Cline1 f d) (hf2 : ¬ BV M → Cline2 f d e) (hs : Slopes f β) (hg : ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0) (x : ℝ) (π : Policy Ω) (hp : Admissible M (q+r) x π) (T : ℝ≥0) :
  let α := q+r;
    let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)) ∂(pathMeasure (fun s => π.L s ω)) ∂P;
    let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)) ∂(pathMeasure (fun s => π.R s ω)) ∂P;
    let Wp := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)*w (reserve M x π t.toNNReal ω)) ∂volume ∂P;
    let Wn := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (-(Real.exp (-α*t)*w (reserve M x π t.toNNReal ω))) ∂volume ∂P;
    (L : EReal) - (β : EReal)*(R : EReal) + (r : EReal)*((Wp : EReal)-(Wn : EReal)) +
      ((Real.exp (-α*(T : ℝ))*f 0 : ℝ) : EReal) ≤ (f x : EReal) := by
  sorry

end Mata2024
