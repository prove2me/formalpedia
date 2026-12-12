-- Prove2me | Theorems.hex_16.hex_c1.Thm_MindUploadingTheory_mut33_clock_delay_stability_classification
-- name    : MindUploadingTheory.mut33_clock_delay_stability_classification
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:55:29.424903+00:00
-- url     : https://prove2.me/theorems/16c1de9c-7897-5978-88bb-e41bcfa6bc35
-- title:
--   C18: exact stable, neutral and unstable clock-delay regimes
-- statement:
--   For positive gain, speed and delay, asymptotic and uniform exponential stability hold exactly when k a tau is below pi/2. At equality the specified cosine solution does not decay. Above the boundary a characteristic root with positive real part yields an explicitly represented real solution with unbounded absolute values. Thus failure of stability is witnessed, not merely inferred from the negation of a sufficient condition.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C18 and C18-L1/L2. The scalar delay stability boundary is Hayes' classical result, checked against J. Nishiguchi, Stability region and critical delay, arXiv:2109.10426v2, Theorem 2.1 and the spectral-stability discussion. https://arxiv.org/html/2109.10426v2

import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut33_clock_delay_stability_classification (a k τ : ℝ) (ha : 0 < a) (hk : 0 < k) (hτ : 0 < τ) :
    (MUT_DelayAsymptoticallyStable (k*a) τ ↔ k*a*τ < Real.pi/2) ∧
    (MUT_DelayExponentiallyStable (k*a) τ ↔ k*a*τ < Real.pi/2) ∧
    (k*a*τ = Real.pi/2 →
      MUT_ScalarDelaySolution (k*a) τ (fun t => Real.cos (k*a*t)) ∧
      ¬ Tendsto (fun t : ℝ => Real.cos (k*a*t)) atTop (nhds 0)) ∧
    (Real.pi/2 < k*a*τ →
      ∃ z : ℂ, MUT_DelayCharacteristic (k*a) τ z = 0 ∧ 0 < z.re ∧
        MUT_ScalarDelaySolution (k*a) τ
          (fun t => Real.exp (z.re*t)*Real.cos (z.im*t)) ∧
        ¬ BddAbove {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
          r = |Real.exp (z.re*t)*Real.cos (z.im*t)|}) := by sorry

end MindUploadingTheory
