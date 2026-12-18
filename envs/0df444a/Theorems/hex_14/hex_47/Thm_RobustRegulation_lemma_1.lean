-- Prove2me | Theorems.hex_14.hex_47.Thm_RobustRegulation_lemma_1
-- name    : RobustRegulation.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:12.747744+00:00
-- url     : https://prove2.me/theorems/1447e970-171b-5466-bee9-f8309b6c73ac
-- title:
--   Lemma 1 — implementability implies externality-report independence and coordinatewise monotonicity
-- statement:
--   Let the paper's $d$-dimensional main model be given. If an allocation $q(\theta,\xi)$ is implementable by some direct payment rule satisfying (IC), then there is an allocation $\widehat q:\Theta\to[0,A]$ which is coordinatewise nondecreasing and such that, for $F$-almost every $\theta$, $q(\theta,\xi)=\widehat q(\theta)$ for every $\xi\ge0$.
--
--   Differences from the source:
--   - encoding: the source writes the product domain, range, and implementability in prose and notation → Lean packages the standing assumptions in `MainModel` and unfolds implementability as the full direct-mechanism IC predicate; reason: this is a definitional encoding of the same domain and quantifiers.
-- source:
--   arXiv:2603.15832v2, Lemma 1, printed p. 8, PDF p. 9

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory

namespace RobustRegulation

/-- Kang (2026), Lemma 1, printed p. 8 (PDF p. 9). -/
theorem lemma_1 (M : MainModel) (q : FullAllocation M) (hq : Implementable M q) :
    ∃ qhat : ReducedAllocation M,
      (∀ θ ∈ M.env.Θ, QuantityFeasible M (qhat θ)) ∧
      M.env.Nondecreasing qhat ∧
      ∀ᵐ θ ∂M.env.F, θ ∈ M.env.Θ → ∀ ξ, q θ ξ = qhat θ := by sorry

end RobustRegulation
