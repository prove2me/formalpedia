-- Prove2me | Theorems.hex_3d.hex_14.Thm_RankingQueryCost_Joint_lemma_4_9
-- name    : RankingQueryCost.Joint.lemma_4_9
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-11-08T13:25:42.2972+00:00
-- url     : https://prove2.me/theorems/3d145f9d-d163-49d3-bfa3-68b103c6b3b7
-- title:
--   Lemma 4.9 — Clean accuracy
-- statement:
--   Standing domain: $n\ge16$ is divisible by four, $N=\binom n2$, and the supplied total budget obeys $0\le s\le\lfloor N/32\rfloor$, except for the explicitly generalized band-closure statement. All ranks permute $0,\ldots,n-1$; estimates range over the continuous set $Q$ defined in §2.1.
--
--   For every randomized causal protocol achieving actual precision $0\le\varepsilon\le\varepsilon_0$ in every clean world, its hard identity budget $B$ satisfies, for an absolute $c>0$,
--
--   $$B\ge cA_\varepsilon.$$
--
--   The output ranges over the full continuous set $Q$, including ties and nonintegral coordinates. The exact-accuracy endpoint uses the source convention $A_0=n\log_2n$. No faults are needed for this order-resolution obstruction.
--
--   **Formalization Note** The lower-bound and operational-infimum classes also permit divergent private paths, which never contribute to success. This enlarges those classes and strengthens the lower claim. Every constructed upper implementation must return on every tape, so all original every-path output, safety and refusal guarantees are retained.
--
--   Differences from the source:
--   - encoding: n labelled objects and unordered distinct comparison identities → Fin n labels and increasing representatives of unordered pairs; reason: this is a bijective representation and leaves the estimate space continuous
--   - generalization: the source query tasks with returned real estimates and hard identity budgets → a larger measurable private-tape protocol class whose divergent paths count as failures, with every finite upper witness required to halt on all tapes; reason: the source lower-bound arguments still apply when divergence is failure; each source protocol is included, and the explicit always-halting finite upper witnesses recover the original actual, every-path safe and dual guarantees
--   - encoding: O, Omega or Theta comparison with the stated parameter dependence → positive comparison constants quantified before every instance parameter and a finite operational optimum where applicable; reason: this spells out the same asymptotic contract without selecting a numeric universal comparison constant
--   - encoding: A_x is specified for x positive, with the separate endpoint A_0 → the clean lower bound quantifies nonnegative real precisions, including zero; reason: negative precision is outside the source definition of A_x and cannot satisfy actual accuracy
-- source:
--   Chaoqiang Fu, Yifan Su, Daofeng Li, STOC 2027 submission #812 (October 2026), Lemma 4.9, p. 23, PDF p. 24; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/812.pdf

import Definitions.hex_83.hex_0d.Def_RankingQueryCost_Joint_Interaction
import Definitions.hex_85.hex_d2.Def_RankingQueryCost_Joint_Scale

set_option autoImplicit false

namespace RankingQueryCost.Joint

/-- Lemma 4.9, p. 23 / PDF 24, including exact accuracy at ε = 0 via A₀. -/
theorem lemma_4_9 :
    ∃ c : ℝ, 0 < c ∧ ∀ (n B : ℕ) (ε : ℝ),
      Admissible n 0 → 0 ≤ ε → ε ≤ precisionCeiling →
      ∀ A : QueryPolicy n, HardBudget 0 0 B A → Actual 0 0 ε A →
        c * resolutionCost n ε ≤ (B : ℝ) := by sorry

end RankingQueryCost.Joint
