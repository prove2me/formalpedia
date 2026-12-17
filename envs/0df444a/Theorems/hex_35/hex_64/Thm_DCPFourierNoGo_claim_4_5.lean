-- Prove2me | Theorems.hex_35.hex_64.Thm_DCPFourierNoGo_claim_4_5
-- name    : DCPFourierNoGo.claim_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:55.318752+00:00
-- url     : https://prove2.me/theorems/356408f1-e409-55b1-ab61-578e0fd791fe
-- title:
--   Claim 4.5 — digest-reconstructed Step-3 state is close to Simon's exact Step-3 state
-- statement:
--   Throughout, $n\ge1$ and $N=2^n$. With the parameters of Claim 4.4 ($m=L\cdot s$, $\ell\le n$, $2^r\le n$, $2^s\le n^c$), let $\rho^{(3)}_d$ be Simon's exact Step-3 state after the Fourier labels are discarded. Let $\widehat{\rho}^{(3,\ell)}_d$ be the state obtained by computing the summaries from the digests $q_1,\dots,q_m$ and then discarding the digests. Then
--
--   $$
--   \tfrac12\big\|\rho^{(3)}_d-\widehat{\rho}^{(3,\ell)}_d\big\|_1\le m\,n^{c+1}\cdot2^{\ell-n}.
--   $$
--
--   So Simon's Step 3 can be simulated, up to this error, from the top $n-\ell$ bits of each label.
--
--   Differences from the source:
--   - generalization: L = m/(c log n) blocks of s = c log n coordinates and r = log n summary bits (tacitly integers) → arbitrary naturals L, s, r with m = L·s, 2^r ≤ n and 2^s ≤ n^c (c real); reason: when log n and c log n are integers, r = log n and s = c log n satisfy the hypotheses with equality, so the paper's case is covered
--   - generalization: ℓ = ⌊2n/3⌋ (Definition 4.2) → any shift ℓ ≤ n; reason: ⌊2n/3⌋ ≤ n; the paper's ℓ is one instance
--   - generalization: d ∈ {0,1} (Section 4's notation for the least-significant bit of d) → every secret d ∈ Z_N, sign (−1)^{d h} computed from d's representative in [0, N); reason: the state depends only on d mod 2; d = 0, 1 is the paper's case
--   - reading: "Simon's exact Step-3 state after discarding the Fourier labels" → the Step-3 state with y discarded and the measured value z kept as a classical register; reason: only the labels are discarded; z is classical information of Step 3 (p. 4). Tracing out z as well cannot increase the trace distance, so the bound also covers the state without z
--   - encoding: digest H_j(y_j) = q_j + 1 ∈ [K] → q_j ∈ Fin K; reason: same relabelling as [K] ↦ Fin K; the summaries are computed from q_j either way
--   - encoding: (−1)^{d(f⁰_y(b) − f⁰_y(b′))} → (−1)^{d f⁰_y(b)} · (−1)^{d f⁰_y(b′)}; reason: equal for all integers since (−1)^{−k} = (−1)^k
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Claim 4.5, p. 10

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3

namespace DCPFourierNoGo

/-- **Claim 4.5** (arXiv:2609.40062v1, p. 10). Under the parameters of Claim 4.4 (`n ≥ 1`,
`m = L·s`, `ℓ ≤ n`, `2^r ≤ n`, `2^s ≤ n^c`), for every secret `d`, Simon's exact Step-3 state
`ρ^{(3)}_d` (Fourier labels discarded) and the state `ρ̂^{(3,ℓ)}_d` obtained by computing the
summaries from the digests `q_1, …, q_m` and then discarding them satisfy
`½‖ρ^{(3)}_d − ρ̂^{(3,ℓ)}_d‖₁ ≤ m n^{c+1} 2^{ℓ−n}`. -/
theorem claim_4_5 (n L s r ℓ : ℕ) (c : ℝ) (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) (d : ZMod (2 ^ n)) :
    (1 / 2 : ℝ) * WildeQIT.traceNorm
        (rho3 r (L := L) (s := s) d - rho3hat r ℓ (L := L) (s := s) d) ≤
      ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n := by sorry

end DCPFourierNoGo
