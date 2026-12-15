-- Prove2me | Theorems.hex_36.hex_bc.Thm_InfoCausalityTLM_eq_A26_A27
-- name    : InfoCausalityTLM.eq_A26_A27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:00.635722+00:00
-- url     : https://prove2.me/theorems/36bce17a-f798-5efe-8e6f-4d39a7a4c2f5
-- title:
--   Eqs. (A26)–(A27) (corrected: pairing of square roots in (A27)) — the optimal $\varepsilon$ gives Landau's form of the TLM inequality
-- statement:
--   Let $P$ be a binary non-signaling box with non-deterministic marginals. Write $L=|D_{0,0}D_{1,0}-D_{0,1}D_{1,1}|$ and
--
--   $$
--   R=\sqrt{1-D_{0,0}^2}\sqrt{1-D_{1,0}^2}+\sqrt{1-D_{0,1}^2}\sqrt{1-D_{1,1}^2}.
--   $$
--
--   (i) If $\varepsilon\in(-1,1)$ satisfies (A26),
--   $\frac{1+\varepsilon}{1-\varepsilon}=\sqrt{\frac{(1-D_{0,1}^2)(1-D_{1,0}^2)}{(1-D_{0,0}^2)(1-D_{1,1}^2)}}$,
--   and the determinant condition (A25) holds at this $\varepsilon$, then $L\le R$ (A27).
--   (ii) If $P$ satisfies generalized information causality (2) for the parity protocol family, then $L\le R$.
--
--   Differences from the source:
--   - correction: right side of (A27) $\sqrt{1-D_{0,0}^2}\sqrt{1-D_{0,1}^2}+\sqrt{1-D_{1,0}^2}\sqrt{1-D_{1,1}^2}$ → $\sqrt{1-D_{0,0}^2}\sqrt{1-D_{1,0}^2}+\sqrt{1-D_{0,1}^2}\sqrt{1-D_{1,1}^2}$; reason: substituting (A26) into (A25) gives $L^2\le(\sqrt{(1-D_{0,0}^2)(1-D_{1,0}^2)}+\sqrt{(1-D_{0,1}^2)(1-D_{1,1}^2)})^2$, and this is Landau's form [14]; the printed pairing fails for quantum correlations: the maximally entangled two-qubit state with coplanar measurements at angles $\alpha=(0,1)$, $\beta=(0.3,2)$ has zero marginals and $D_{x,y}=\cos(\alpha_x-\beta_y)$, giving $L\approx0.956$ against a printed right side $\approx0.811$ (the corrected right side is $\approx0.956$)
--   - reading: "choose the parameter $\varepsilon$ such that (A26), which leads to (A27)" → (i) the implication at any $\varepsilon\in(-1,1)$ satisfying (A26), and (ii) (A27) for every box satisfying generalized IC; reason: (i) is the computation on the page, (ii) is the role of (A27) in the proof of Theorem 1, including the boxes with some $D_{x,y}=\pm1$, where (A26) has no solution and (A27) follows from (A25) by letting $\varepsilon\to\pm1$
--   - encoding: correlators $D_{x,y}$ of a box → hypothesis $|\langle a_x\rangle|<1$, $|\langle b_y\rangle|<1$; reason: nondegeneracy condition that excludes only the boxes where (4) is undefined
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eqs. (A26)–(A27), p. 8

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Eqs. (A26)–(A27), p. 8, with the pairing of the
square roots in (A27) corrected. For a non-signaling box with non-deterministic marginals:
(i) if `ε ∈ (−1, 1)` satisfies (A26),
`(1+ε)/(1−ε) = √((1 − D²_{0,1})(1 − D²_{1,0}) / ((1 − D²_{0,0})(1 − D²_{1,1})))`,
and (A25) holds at `ε`, then
`|D_{0,0}D_{1,0} − D_{0,1}D_{1,1}| ≤ √(1 − D²_{0,0}) √(1 − D²_{1,0}) + √(1 − D²_{0,1}) √(1 − D²_{1,1})`
(Landau's form of the TLM inequality);
(ii) if the box satisfies generalized IC (2) for the parity protocol family, the same inequality
holds. -/
theorem eq_A26_A27 (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P) :
    (∀ ε : ℝ, -1 < ε → ε < 1 →
      (1 + ε) / (1 - ε) =
          Real.sqrt ((1 - D P 0 1 ^ 2) * (1 - D P 1 0 ^ 2) /
            ((1 - D P 0 0 ^ 2) * (1 - D P 1 1 ^ 2))) →
      (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ^ 2 ≤
          ((1 + ε) / (1 - ε) * (1 - D P 0 0 ^ 2) + 1 - D P 0 1 ^ 2) *
            ((1 - ε) / (1 + ε) * (1 - D P 1 0 ^ 2) + 1 - D P 1 1 ^ 2) →
      |D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1| ≤
        Real.sqrt (1 - D P 0 0 ^ 2) * Real.sqrt (1 - D P 1 0 ^ 2)
          + Real.sqrt (1 - D P 0 1 ^ 2) * Real.sqrt (1 - D P 1 1 ^ 2)) ∧
    (ParityGIC P →
      |D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1| ≤
        Real.sqrt (1 - D P 0 0 ^ 2) * Real.sqrt (1 - D P 1 0 ^ 2)
          + Real.sqrt (1 - D P 0 1 ^ 2) * Real.sqrt (1 - D P 1 1 ^ 2)) := by sorry

end InfoCausalityTLM
