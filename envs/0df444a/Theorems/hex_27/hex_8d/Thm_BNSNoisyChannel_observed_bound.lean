-- Prove2me | Theorems.hex_27.hex_8d.Thm_BNSNoisyChannel_observed_bound
-- name    : BNSNoisyChannel.observed_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:16.843245+00:00
-- url     : https://prove2.me/theorems/278db452-105d-505f-96e2-54b68ea29639
-- title:
--   Observed-channel capacity bound (Sec. XI A, Eq. (11.21)) — $S(\Sigma)\le C(\{\mathcal N_m\})$
-- statement:
--   Let $M$ be a finite outcome set, $\mathcal N_m$ ($m\in M$) quantum operations from $H_c=\mathbb C^c$ to $\mathbb C^o$ whose sum is trace-preserving, and $H_s=\mathbb C^s$ a finite-dimensional source space. Then the limit
--   $$C(\{\mathcal N_m\})=\lim_{n\to\infty}\frac1n\sup_{\mathcal C,\rho}\sum_{\vec m\in M^n}\operatorname{tr}\big((\mathcal N_{\vec m}\circ\mathcal C)(\rho)\big)\,I(\rho,\mathcal N_{\vec m}\circ\mathcal C)\qquad(11.21)$$
--   exists, where $\mathcal N_{\vec m}=\mathcal N_{m_1}\otimes\cdots\otimes\mathcal N_{m_n}$, $\rho$ ranges over density operators on $H_s^{\otimes n}$, $\mathcal C$ over trace-preserving $H_s^{\otimes n}\to H_c^{\otimes n}$, and zero-trace terms count as $0$. Moreover, for every source $\Sigma$ on $H_s$, trace-preserving encodings $\mathcal C_n$ and trace-preserving decodings $\mathcal D_{n,\vec m}$ from $(\mathbb C^o)^{\otimes n}$ to $H_s^{\otimes n}$, one for each measurement record $\vec m\in M^n$, with $F_e(\rho_s^n,T^n)\to1$ where $T^n=\sum_{\vec m}\mathcal D_{n,\vec m}\circ\mathcal N_{\vec m}\circ\mathcal C_n$, the entropy rate satisfies $S(\Sigma)\le C(\{\mathcal N_m\})$.
--
--   Differences from the source:
--   - reading: 'allowing the decoder to choose different decodings D_m depending on the measurement result m' (one use) → for n uses the decoder sees the whole record m⃗ ∈ M^n and applies a trace-preserving D_{n,m⃗}; T^n = Σ_m⃗ D_{n,m⃗} ∘ N_{m⃗} ∘ C_n; reason: the observer's result for each use is sent to the decoder (p. 20); with block decoding the decoder holds all n results; T^n is trace-preserving
--   - generalization: N_m on H_c → N_m from C^c to C^o; reason: the paper's results hold for different input and output spaces (p. 14); o = c is the paper's case
--   - reading: C_n maximizes over 'C_n, rho' (11.21) → rho ranges over density operators on the source space H_s^{tensor n}, H_s arbitrary; reason: the encodings map H_s^{tensor n} to H_c^{tensor n} as in the n-codes of Sec. VIII A; H_s = H_c is a special case
--   - encoding: tr(...) I(...) with zero trace → the product with the zero trace, i.e. 0; reason: (7.3) is undefined there and such a term has weight 0
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - encoding: sequences of codes indexed by n = 1, 2, ... → hypotheses on encodings and decodings for n >= 1; the state at n = 0 is unused; reason: the paper's sequences start at n = 1
--   - encoding: Hilbert spaces (standing assumption: finite-dimensional, nonzero) → finite types s, c with [Nonempty s] [Nonempty c]; reason: the paper's discrete channels have nonzero finite dimension (p. 3)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Observed-channel capacity bound (Sec. XI A, Eq. (11.21)), p. 21

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. XI A, Eq. (11.21), pp. 21–22: for a finite outcome set `M`, quantum operations `N_m` from
`ℂ^c` to `ℂ^o` whose sum is trace-preserving, and a finite-dimensional source space `H_s = ℂ^s`, the
limit `C({N_m}) = lim_n C_n({N_m}) / n` of (11.21) exists; and for every source `Σ` on `H_s`,
trace-preserving encodings `C_n : H_s^{⊗n} → H_c^{⊗n}` and trace-preserving decodings
`D_{n,m⃗} : H_o^{⊗n} → H_s^{⊗n}`, one per measurement record `m⃗ ∈ M^n`, with `F_e(ρ_s^n, T^n) → 1`
where `T^n = Σ_{m⃗} D_{n,m⃗} ∘ (N_{m₁} ⊗ ⋯ ⊗ N_{mₙ}) ∘ C_n`: `S(Σ) ≤ C({N_m})`. -/
theorem observed_bound {s c o M : Type} [Fintype s] [DecidableEq s] [Fintype c] [DecidableEq c]
    [Fintype o] [DecidableEq o] [Fintype M] [DecidableEq M] [Nonempty s] [Nonempty c]
    (N : M → Op c o) (hN : ∀ m, IsQuantumOperation (N m)) (hsum : IsChannel (∑ m, N m)) :
    Tendsto (fun n : ℕ => obsCapN s N n / n) atTop (𝓝 (obsCap s N)) ∧
    ∀ (src : QuantumSource s) (C : ∀ n : ℕ, Op (Fin n → s) (Fin n → c))
      (D : ∀ n : ℕ, (Fin n → M) → Op (Fin n → o) (Fin n → s)),
      (∀ n, 1 ≤ n → IsChannel (C n)) → (∀ n, 1 ≤ n → ∀ m, IsChannel (D n m)) →
      Tendsto (fun n : ℕ => entFidelity (src.state n) (observedCoding N (C n) (D n))) atTop (𝓝 1) →
      src.entropyRate ≤ obsCap s N := by sorry

end BNSNoisyChannel
