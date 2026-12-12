-- Prove2me | Theorems.hex_19.hex_6c.Thm_ExPostPrivacy_positive_moment_boundary
-- name    : ExPostPrivacy.positive_moment_boundary
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:30:16.944242+00:00
-- url     : https://prove2.me/theorems/196c8777-28f9-5242-99e2-f49267257595
-- title:
--   One-sided uniform privacy boundary from positive conditional moments
-- statement:
--   For one ordered pair of inputs assume the two conditional laws are equivalent at every history and request. For each positive r let the first law's conditional expectation of exp(r L − r(r+1)c) be at most one, where L is the ordered log likelihood and c is a measurable nonnegative charge. Then the first finite transcript laws are absolutely continuous with respect to the second, and under the first path law the chance of ever reaching cumulative charge A plus the Gaussian mixture term mix(2A,γ,β) in privacy loss is at most β, for γ positive and β strictly between zero and one.
-- source:
--   Supporting theorem for the corrected Theorem 5 of Rogers et al. https://arxiv.org/pdf/2306.13824, using a half-normal mixture over positive tilts.

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem positive_moment_boundary {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Process X R Y) (A : RequestStrategy R Y) (x x' : X) (c : Charge R Y)
    (γ β : ℝ) (hg : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ n h,
      let U := (P.rule n h).law x
      let V := (P.rule n h).law x'
      U ≪ V ∧ V ≪ U ∧ ∀ r : ℝ, 0 < r →
        (∫⁻ y, (U.rnDeriv V y)^r *
          ENNReal.ofReal (Real.exp (-(r*(r+1)*c.val n h y))) ∂U) ≤ 1) :
    (∀ m, front P A m x ≪ front P A m x') ∧
      interLaw P A x (crossing P A x x' c γ β) ≤ ENNReal.ofReal β := by sorry

end ExPostPrivacy
