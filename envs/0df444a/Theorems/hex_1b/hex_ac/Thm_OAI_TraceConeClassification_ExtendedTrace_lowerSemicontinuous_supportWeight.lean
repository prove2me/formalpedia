-- Prove2me | Theorems.hex_1b.hex_ac.Thm_OAI_TraceConeClassification_ExtendedTrace_lowerSemicontinuous_supportWeight
-- name    : OAI.TraceConeClassification.ExtendedTrace.lowerSemicontinuous_supportWeight
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T13:49:54.051151+00:00
-- url     : https://prove2.me/theorems/1bac14d8-26b4-582b-aab3-3b3d5d23587d
-- title:
--   The support weight of an extended trace (0 where τ vanishes, ∞ elsewhere) is lower semicontinuous
-- statement:
--   Let $A$ be a non-unital complex C*-algebra (with its usual order of positive elements) and $\tau$ an extended trace on $A$ (an additive, positively homogeneous, tracial, lower-semicontinuous map $A_+\to[0,\infty]$ with $\tau(0)=0$; bundle `Def_TraceIdealTransportSupport`). Then the function $A_+\to[0,\infty]$ that is $0$ at $a$ when $\tau(a)=0$ and $\infty$ when $\tau(a)\neq0$ is lower semicontinuous on $A_+$ with the norm topology. Equivalently, the zero set $\{a\in A_+:\tau(a)=0\}$ is closed in $A_+$.
--
--   OpenAI's challenge uses this to make that function an extended trace, the support weight of $\tau$, whose finite ideal it takes as the zero ideal of $\tau$. In the paper the support weight is the limit $\lim_{r\uparrow\infty} r\tau=\tau_{\mathrm{Ker}(\tau)}$ of (2.7) in the proof of Proposition 2.2 (p. 10), about which the paper says "for the second limit use whether its trace is zero or positive".
--
--   Source: OpenAI's openai/math, result family 301 ("Trace cones and Razak–Jacelon stabilization"), comparator challenge `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` at commit 3344da5, published here verbatim apart from `lemma` written `theorem` and the challenge's namespace and variable lines repeated around it. Preprint: OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf) (September 25, 2026).
-- source:
--   OpenAI, "The trace cone classifies Razak-Jacelon stabilizations" (preprint, September 25, 2026), (2.7) in the proof of Proposition 2.2, p. 10, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf; OpenAI Math Release, result family 301; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean, Apache License 2.0

import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace
theorem lowerSemicontinuous_supportWeight (τ : ExtendedTrace A) :
    LowerSemicontinuous (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) := by
  sorry
end ExtendedTrace
end TraceConeClassification
end

end OAI
