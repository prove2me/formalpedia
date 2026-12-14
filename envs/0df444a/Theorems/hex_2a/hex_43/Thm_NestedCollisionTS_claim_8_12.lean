-- Prove2me | Theorems.hex_2a.hex_43.Thm_NestedCollisionTS_claim_8_12
-- name    : NestedCollisionTS.claim_8_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:51.960361+00:00
-- url     : https://prove2.me/theorems/2a430c6f-a8d2-51d3-b276-24603765e163
-- title:
--   Claim 8.12 (proof of Theorem 8.11) — K_sol ≥ S/2 for k_i = S^{ℓ+i}, K = 2S^{2ℓ} (corrected: K_sol ≥ S/2 in place of K_sol ≥ S for ℓ ≥ 2; constant term −2S^{2ℓ})
-- statement:
--   **Claim 8.12** (in the proof of Theorem 8.11, arXiv:2602.23763v3, p. 49). Set $k_i=S^{\ell+i}$ and $K=2S^{2\ell}$, as two lines earlier. Let $K_{sol}$ be the non-negative root of
--   $$f(x)=x^\ell+\sum_{i=0}^{\ell-1}k_{\ell-i}x^i-K=x^\ell+\sum_{i=0}^{\ell-1}S^{2\ell-i}x^i-2S^{2\ell}.$$
--   Then $K_{sol}\ge S/2$ for every $\ell\ge1$ and $S\ge1$, and $K_{sol}\ge S$ when $\ell=1$ (there $K_{sol}=S^2$).
--
--   The printed claim says $K_{sol}\ge S$ and is false for $\ell\ge2$ (see DISPROOF.md). The corrected bound holds because $f(S/2)\le S^{2\ell}\big(\sum_{i=0}^{\ell}2^{-i}-2\big)<0$ and $f$ is increasing on $[0,\infty)$.
--
--   Differences from the source:
--   - correction: constant term −S^{2ℓ} in the displayed f → constant term −2S^{2ℓ}; reason: K = 2S^{2ℓ} is set two lines earlier and the claim's proof uses −2S^{2ℓ}; with −S^{2ℓ} the root is 0 (f(0) = k_ℓ − S^{2ℓ} = 0)
--   - correction: K_sol ≥ S → K_sol ≥ S/2 for every ℓ, and K_sol ≥ S kept for ℓ = 1; reason: counterexample: ℓ = 2, S = 2 gives f(x) = x² + 8x − 16 with root 4√2 − 4 ≈ 1.657 < 2; in general f(S) = S^ℓ + (ℓ−2)S^{2ℓ} > 0 for ℓ ≥ 2, so K_sol < S; the proof's computation of f(S+1) is wrong. S/2 holds for all ℓ ≥ 1, S ≥ 1; for ℓ = 1 the printed K_sol ≥ S holds (K_sol = S²) and is kept
--   - encoding: "the only non-negative real root" → any real K_sol ≥ 0 with f(K_sol) = 0; reason: the root is unique
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Claim 8.12 (proof of Theorem 8.11), p. 49

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Claim 8.12** (proof of Theorem 8.11, arXiv:2602.23763v3, p. 49; corrected: `K_sol ≥ S/2` in
place of `K_sol ≥ S` for `ℓ ≥ 2`, constant term `−2S^{2ℓ}`). With `k_i = S^{ℓ+i}` and `K = 2S^{2ℓ}` (set in the
proof two lines earlier), let `K_sol` be the non-negative real root of
`f(x) = x^ℓ + ∑_{i=0}^{ℓ-1} k_{ℓ-i} x^i − K = x^ℓ + ∑_{i=0}^{ℓ-1} S^{2ℓ-i} x^i − 2S^{2ℓ}`. Then
`K_sol ≥ S/2`, and `K_sol ≥ S` when `ℓ = 1` (there `f(x) = x − S²`, so `K_sol = S²`).

The printed claim (`K_sol ≥ S`, constant term `−S^{2ℓ}`) is false: with `−S^{2ℓ}` the root is `0`;
with `−2S^{2ℓ}` and `ℓ = 2`, `S = 2` one gets `f(x) = x² + 8x − 16`, whose root `4√2 − 4 ≈ 1.657`
is `< S` (in general `f(S) = S^ℓ + (ℓ−2)S^{2ℓ} > 0` for `ℓ ≥ 2`). `S/2` holds because
`f(S/2) ≤ S^{2ℓ}(∑_{i=0}^{ℓ} 2^{-i} − 2) < 0` and `f` is increasing on `[0, ∞)`. -/
theorem claim_8_12 (l S : ℕ) (hl : 1 ≤ l) (hS : 1 ≤ S) (Ksol : ℝ) (h0 : 0 ≤ Ksol)
    (hroot : fSol l (2 * S ^ (2 * l)) (fun i => S ^ (l + i)) Ksol = 0) :
    (S : ℝ) / 2 ≤ Ksol ∧ (l = 1 → (S : ℝ) ≤ Ksol) := by sorry

end NestedCollisionTS
