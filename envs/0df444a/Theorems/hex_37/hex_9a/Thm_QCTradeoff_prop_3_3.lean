-- Prove2me | Theorems.hex_37.hex_9a.Thm_QCTradeoff_prop_3_3
-- name    : QCTradeoff.prop_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:32.760665+00:00
-- url     : https://prove2.me/theorems/379ab432-b284-5a83-85af-5d1808a721b3
-- title:
--   Proposition 3.3 — $M(E,R)$ is the infimum with equality constraint $S(A:C)=R$ (corrected: $0\le R\le H(p)$)
-- statement:
--   Let $E$ be a valid ensemble and $0\le R\le H(p)$. Then
--   $$M(E,R)=\inf_{p(\cdot|\cdot)}\{S(A:B|C):S(A:C)=R\}\quad(\text{Eq. }(46)),$$
--   with an equality condition in the infimum, the infimum over classical channels into finite alphabets of any size.
--
--   Differences from the source:
--   - correction: Eq. (46) for every R (no range stated) → hypothesis 0 ≤ R ≤ H(p); reason: for R > H(p) no channel has S(A : C) = H(i : j) = R, since H(i : j) ≤ H(p): the right side of (46) is an infimum over the empty set, +∞ by the usual convention, while M(E, R) = 0 (take j = i). Example: E = {|0⟩, |1⟩}, p = (1/2, 1/2), R = 2. The proof in Appendix A.1 (p. 46) assumes S(A : C₁) < R ≤ H(p). Lean's real sInf ∅ = 0 would make the unrestricted equation hold only through that junk value, so the range is stated
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 3.3, p. 14

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Proposition 3.3** (arXiv:quant-ph/0204038v1, p. 14, Eq. (46); corrected: `R ≤ H(p)`). For a valid
ensemble `E` and `0 ≤ R ≤ H(p)`, `M(E, R) = inf_{p(·|·)} {S(A : B|C) : S(A : C) = R}`, the infimum with
an equality constraint. -/
theorem prop_3_3 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) (R : ℝ) (hR0 : 0 ≤ R) (hRH : R ≤ BBPSSW.Distill.shannonBits E.p) :
    Mfun E R = sInf {x : ℝ | ∃ (k : ℕ) (ch : ι → Fin k → ℝ), IsStochastic ch ∧
      perfAC E ch = R ∧ x = perfABgC E ch} := by sorry

end QCTradeoff
