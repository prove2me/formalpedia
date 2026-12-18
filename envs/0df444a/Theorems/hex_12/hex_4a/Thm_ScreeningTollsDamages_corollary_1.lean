-- Prove2me | Theorems.hex_12.hex_4a.Thm_ScreeningTollsDamages_corollary_1
-- name    : ScreeningTollsDamages.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:55.356901+00:00
-- url     : https://prove2.me/theorems/124a9223-2764-5a1b-bc95-60245003f595
-- title:
--   Corollary 1 — with $\gamma=0$ and $s_A+s_B=1$, a positive boundary covariance (7) makes damages optimal
-- statement:
--   Suppose Assumption 1 holds, $\gamma = 0$, $s_A, s_B > 0$, $s_A + s_B = 1$, and the market-clearing toll for good $B$ satisfies $0 < c_B^* < 1$. If for some $\tilde b \in (c_B^*, 1)$ the covariance of $F_{A|B}(b - c_B^* \mid b)/f_{A|B}(b - c_B^* \mid b)$ and $(\tilde b - b)_+$ under the probability measure on $[c_B^*, 1]$ with density proportional to $f(b - c_B^*, b)$ is positive (7), then damages are optimal.
--
--   Differences from the source:
--   - generalization: damages are optimal → some feasible mechanism has a strictly larger objective than every feasible mechanism that does not use damages; reason: this implies that every optimal mechanism (if one exists) uses damages without presupposing that an optimum exists; it is what the proof (C.5 via Theorem 2 and Lemma 1) establishes: a damaged mechanism strictly improves on the market-clearing toll mechanism, the best undamaged one
--   - encoding: the conditional covariance in (7) → E[Rh] − E[R]E[h] with E[φ] = ∫_{c_B*}^1 φ(b) f(b − c_B*, b) db / ∫_{c_B*}^1 f(b − c_B*, b) db; reason: this is the covariance under the stated probability measure
--   - encoding: F with Lipschitz density f; conditional inverse anti-hazard rates F_{A|B}(a|b)/f_{A|B}(a|b), F_{B|A}(b|a)/f_{B|A}(b|a) → the measure with density f on [0,1]² (Lipschitz for the max-norm); ∫_0^a f(t,b) dt / f(a,b) and ∫_0^b f(a,t) dt / f(a,b); reason: f_{A|B}(a|b) = f(a,b)/f_B(b) and F_{A|B}(a|b) = ∫_0^a f(t,b) dt / f_B(b), so the positive marginal cancels; Lipschitz continuity does not depend on the norm of ℝ²
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Corollary 1, p. 17

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

namespace ScreeningTollsDamages

open Mechanism

/-- **Corollary 1** (arXiv:2508.04456v6, Corollary 1, p. 17). Suppose Assumption 1 holds, tolls
are fully wasteful, `γ = 0`, supplies add up to one, `s_A + s_B = 1`, and the market-clearing toll
for good `B` satisfies `0 < c_B^* < 1`. Then damages are optimal if for some `b̃ ∈ (c_B^*, 1)`
`Cov(F_{A|B}(b − c_B^*|b)/f_{A|B}(b − c_B^*|b), (b̃ − b)₊ | a = b − c_B^*) > 0` (7), the
covariance taken with respect to the probability measure on `[c_B^*, 1]` with density
proportional to `f(b − c_B^*, b)`.

**Formalization Note** `s_A, s_B > 0` (p. 6); `(c_A^*, c_B^*)` are market-clearing tolls;
`F_{A|B}(a|b)/f_{A|B}(a|b) = ∫_0^a f(t, b) dt / f(a, b)`. "Damages are optimal": some feasible
mechanism has a strictly larger welfare than every feasible mechanism without damages. -/
theorem corollary_1 (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hsA : 0 < sA)
    (hsB : 0 < sB) (hsum : sA + sB = 1) (cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB)
    (hcB : 0 < cB) (hcB1 : cB < 1) (bt : ℝ) (hbt : cB < bt) (hbt1 : bt < 1)
    (h7 : 0 < condCov (fun b => f (b - cB) b) (fun b => antiHazardA f (b - cB) b)
      (fun b => max (bt - b) 0) cB 1) :
    DamagesOptimal (typeSquare 1) (densityMeasure 1 f) sA sB (fun _ => 1) 0 := by sorry

end ScreeningTollsDamages
