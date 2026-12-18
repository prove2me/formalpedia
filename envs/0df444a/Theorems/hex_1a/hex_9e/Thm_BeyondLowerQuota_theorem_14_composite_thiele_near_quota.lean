-- Prove2me | Theorems.hex_1a.hex_9e.Thm_BeyondLowerQuota_theorem_14_composite_thiele_near_quota
-- name    : BeyondLowerQuota.theorem_14_composite_thiele_near_quota
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:02.517535+00:00
-- url     : https://prove2.me/theorems/1a9e7773-3505-5a27-83d5-2fe9b74e65cb
-- title:
--   Theorem 14 — a composite Thiele rule satisfies apportionment near quota iff it refines SLAV
-- statement:
--   Let $\boldsymbol w=(w_1,w_2,\dots)$ be any sequence of weight functions (zero weights allowed) of finite positive length or of length $\infty$, and $F_{\boldsymbol w}$ the composite Thiele rule (set-valued). Then $F_{\boldsymbol w}$ satisfies apportionment near quota on every apportionment instance if and only if $F_{\boldsymbol w}$ is a refinement of SLAV ($F_{\boldsymbol w}(A,k)\subseteq\mathrm{SLAV}(A,k)$ for every instance).
--
--   Differences from the source:
--   - encoding: a sequence (w_1, w_2, …) of weight functions of length ℓ ∈ ℕ_{>0} ∪ {∞} → len : ℕ∞ with 0 < len and w : ℕ → ℕ → ℝ, the paper's w_j being w (j−1); only the first len functions are used; reason: the same sequences; finite and infinite lengths are both covered
--   - encoding: voting rules defined on every instance → `RuleMap` on instances whose finite voter and candidate types lie in `Type`; `IsVotingRule` for nonempty outputs of size at most k; reason: every finite instance is, up to relabelling, such an instance
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Theorem 14, printed p. 14 (PDF p. 15)

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment

namespace BeyondLowerQuota

/-- **Theorem 14** (arXiv:2606.19968v1, printed p. 14, PDF p. 15). A composite Thiele rule satisfies
apportionment near quota if and only if it is a refinement of SLAV. The composite Thiele rule is
given by any sequence of weight functions (zero weights allowed) of finite positive length or of
length `∞`, with all ties kept; refinement means `F_𝒘(A, k) ⊆ SLAV(A, k)` for every instance. -/
theorem theorem_14_composite_thiele_near_quota (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w) :
    SatisfiesAppNearQuota (compositeThieleRule len w) ↔
      Refines (compositeThieleRule len w) slavRule := by sorry

end BeyondLowerQuota
