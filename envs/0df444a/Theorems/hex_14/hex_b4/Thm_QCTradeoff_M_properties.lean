-- Prove2me | Theorems.hex_14.hex_b4.Thm_QCTradeoff_M_properties
-- name    : QCTradeoff.M_properties
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:42.961494+00:00
-- url     : https://prove2.me/theorems/14b44f39-ccb2-5367-98e2-25da00ae7069
-- title:
--   Properties of $M(E,R)$ — convex, nonincreasing, $M(E,0)=S(E)$, $R+M\ge S(E)$, continuity and Eq. (45), attained infimum
-- statement:
--   Let $E$ be a valid ensemble. On $R\ge0$:
--   1. $M(E,\cdot)$ is convex;
--   2. $M(E,\cdot)$ is nonincreasing;
--   3. $M(E,0)=S(E)$;
--   4. every classical channel $p(\cdot|\cdot)$ satisfies $S(A:C)+S(A:B|C)\ge S(E)$ (Eq. (44));
--   5. $R+M(E,R)\ge S(E)$;
--   6. $M(E,\cdot)$ is continuous, and $M(E,R)\ge M(E,R+\delta)\ge M(E,R)-\delta$ for $\delta\ge0$ (Eq. (45));
--   7. the infimum defining $M(E,R)$ is attained by some classical channel into a finite alphabet (p. 14: "the infimum in the definition of M(E, R) can be replaced by a minimum").
--
--   Differences from the source:
--   - encoding: M(E, ·) as a function of the rate R → properties stated on R ≥ 0 (Set.Ici 0); reason: rates are nonnegative; for R < 0 the defining set is empty
--   - encoding: S(A : C) + S(A : B|C) = S(A : BC) ≥ S(A : B) = S(E) (Eq. (44)) → the inequality S(E) ≤ S(A : C) + S(A : B|C) for every classical channel; reason: the conclusion the paper draws from (44); the intermediate quantity S(A : BC) is not separately defined
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Properties of M(E, R) (Section 3.2, Eqs. (44)-(45), pp. 13-14), p. 13

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Properties of `M(E, R)`** (arXiv:quant-ph/0204038v1, Section 3.2, Eqs. (44)-(45), pp. 13-14).
For a valid ensemble `E`, on `R ≥ 0`:
(i) `M(E, ·)` is convex; (ii) it is nonincreasing; (iii) `M(E, 0) = S(E)`;
(iv) every classical channel satisfies `S(A : C) + S(A : B|C) ≥ S(E)` (Eq. (44)), hence
(v) `R + M(E, R) ≥ S(E)`; (vi) `M(E, ·)` is continuous and
`M(E, R) ≥ M(E, R + δ) ≥ M(E, R) − δ` for `δ ≥ 0` (Eq. (45)); (vii) the infimum defining
`M(E, R)` is attained (p. 14). -/
theorem M_properties {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) :
    ConvexOn ℝ (Set.Ici 0) (Mfun E) ∧
    AntitoneOn (Mfun E) (Set.Ici 0) ∧
    Mfun E 0 = E.entropy ∧
    (∀ (k : ℕ) (ch : ι → Fin k → ℝ), IsStochastic ch → E.entropy ≤ perfAC E ch + perfABgC E ch) ∧
    (∀ R : ℝ, 0 ≤ R → E.entropy ≤ R + Mfun E R) ∧
    ContinuousOn (Mfun E) (Set.Ici 0) ∧
    (∀ R δ : ℝ, 0 ≤ R → 0 ≤ δ → Mfun E (R + δ) ≤ Mfun E R ∧ Mfun E R - δ ≤ Mfun E (R + δ)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ (k : ℕ) (ch : ι → Fin k → ℝ), IsStochastic ch ∧ perfAC E ch ≤ R ∧
      perfABgC E ch = Mfun E R) := by sorry

end QCTradeoff
