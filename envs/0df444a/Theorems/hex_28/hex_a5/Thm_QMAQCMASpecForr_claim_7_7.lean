-- Prove2me | Theorems.hex_28.hex_a5.Thm_QMAQCMASpecForr_claim_7_7
-- name    : QMAQCMASpecForr.claim_7_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:32.071034+00:00
-- url     : https://prove2.me/theorems/28a5d0eb-e82a-5ddd-9731-b77333345870
-- title:
--   Claim 7.7 (corrected: Strong includes y = 0^n) (proof of Lemma 7.3) (p. 34): spectral norms of M^{S,U} and its principal submatrices are within ρ
-- statement:
--   For every multiset $S$, $\kappa\in[0,1]$ and $\rho\ge0$, except with probability at most $2\ell^2e^{-\rho^22^n/(2\ell^2)}$ over $U$ (drawn given $S$ as in $\mathsf{Strong}_\kappa$): $\|M^{S,U}\|\ge\|M^S\|-\rho$ (33a), and $\|M^{S,U}_{[\Delta]}\|\le\|M^S_{[\Delta]}\|+\rho$ for every $\Delta\subseteq S$ (33b).
--
--   Differences from the source:
--   - reading: Claim 7.7 inside the proof of Lemma 7.3 → the lemma's parameters kappa in [0,1] and rho >= 0 as hypotheses; reason: the claim is stated in the proof of Lemma 7.3 for its kappa, rho
--   - reading: M^{S,U} and M^S → principal submatrices on the distinct elements of S of H Pi_U H and of H E_U[Pi_U] H; reason: p. 33: 'we think of M^{S,U} as the sub-matrix of H Pi_U H'
--   - correction: Definition 7.2(b): each y in {0,1}^n \ {0^n} is added to U with probability 1 - (1/2)e^{-kappa gamma_y} → every y including 0^n (probability 1 - (1/2)e^{-kappa l} at y = 0^n); reason: evidence: the remark after Definition 7.2 (p. 32) gives 0^n the probability 1 - e^{kappa l}/2 (sign typo); the proof of Claim 7.8 uses E_U[Pi_U] = Diag(1 - (1/2)e^{-kappa gamma_y}) over all y (p. 35); the purification (86) ranges over all y (p. 52). Under the literal (b), Claim 7.8 fails at kappa = 0 (A^S = id/2 > M^S = id/2 - |+^n><+^n|/2) and Lemma 11.2 fails for a query at 0^n
--   - encoding: multiset S = {s_1,...,s_l} and probabilities over Strong → l-tuple s (distinct elements elems s) and finite sums of the explicit probability weights; reason: Definition 7.2(a) samples the s_i independently; Section 5.3 applies set operations to distinct elements
-- source:
--   arXiv:2511.09551v2, Claim 7.7 (proof of Lemma 7.3), p. 34

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 7.7** (proof of Lemma 7.3; arXiv:2511.09551v2, p. 34). For every multiset `S`, except
with probability at most `2ℓ² e^{−ρ² 2^n / (2ℓ²)}` over `U`, `‖M^{S,U}‖ ≥ ‖M^S‖ − ρ` (33a) and
`‖M^{S,U}_[Δ]‖ ≤ ‖M^S_[Δ]‖ + ρ` for every `Δ ⊆ S` (33b). -/
theorem claim_7_7 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (s : Fin ℓ → Cube n) :
    uProb κ s (fun U => ¬ (opNorm (MS κ s) - ρ ≤ opNorm (MSU s U) ∧
        ∀ Δ : Finset (Cube n), Δ ⊆ elems s →
          opNorm (principal (HUH U) Δ) ≤ opNorm (principal (MSfull κ s) Δ) + ρ)) ≤
      2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2))) := by sorry

end QMAQCMASpecForr
