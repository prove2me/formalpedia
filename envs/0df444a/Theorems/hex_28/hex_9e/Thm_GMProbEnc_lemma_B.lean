-- Prove2me | Theorems.hex_28.hex_9e.Thm_GMProbEnc_lemma_B
-- name    : GMProbEnc.lemma_B
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:45.138622+00:00
-- url     : https://prove2.me/theorems/289e4d68-af47-5b03-85c8-547f51ad5cda
-- title:
--   Lemma B (proof of Theorem 5.2) — the messages that change the adversary's output law carry mass > ε/10
-- statement:
--   **Lemma B** (proof of Theorem 5.2, p. 289), for arbitrary output laws. Let $p$ be a probability distribution on a finite message set $M$, $f:M\to V$, and $p_E\ge\sum_{m\in f^{-1}(v)}p_m$ for every $v$ (for instance $p_E=\max_v\sum_{m\in f^{-1}(v)}p_m$). For each message $m$ let $r_{m,\cdot}$ be a sub-probability law on $V$ (nonnegative, every finite sum at most $1$). Let $\varepsilon>0$ and $\mu\in M$, and suppose $\sum_{m\in M}p_m r_{m,f(m)}>p_E+\varepsilon$. Let $\bar M=\{m\in M: |r_{m,v}-r_{\mu,v}|>\varepsilon^2/10\text{ for some }v\in V\}$. Then
--   $$\sum_{m\in\bar M}p_m>\varepsilon/10.$$
--   In the paper, $r_{m,v}=r^E_{m,v}$ is the probability that the circuit $C_k$ outputs $v$ on inputs $E$ and $\alpha\in E(m)$, and $\varepsilon=\varepsilon_k=1/Q(k)$.
--
--   Differences from the source:
--   - generalization: r^E_{m,v}: the output law of the circuit C_k on E and α ∈ E(m), for k ∈ N', E ∈ S_k, ε_k = 1/Q(k), p_m the law of MG[k] → any finite distribution p on any finite set M, any f, any nonnegative r with every finite sum Σ_v r_{m,v} ≤ 1, any ε > 0; reason: the paper's proof uses only these properties; the circuit's output laws satisfy them, so the statement specializes to the paper's
--   - encoding: p_E = max_v Σ_{m ∈ f^{-1}(v)} p_m → any p_E with Σ_{m ∈ f^{-1}(v)} p_m ≤ p_E for every v; reason: the maximum is such an upper bound, and a larger p_E only strengthens the hypothesis, so the two statements are equivalent
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Lemma B (proof of Theorem 5.2), p. 289

import Mathlib
import Definitions.hex_31.hex_05.Def_GMProbEnc_Basic

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

open Classical in
/-- **Lemma B** (proof of Theorem 5.2) (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984),
p. 289), for arbitrary output laws. Let `p` be a probability distribution on the finite message set
`M`, `f : M → V`, `p_E ≥ ∑_{m ∈ f^{-1}(v)} p_m` for every `v` (in particular `p_E = max_v …`), and
for each message `m` let `r_{m,·}` be a (sub-)probability law on `V` (the law of the circuit's output on
encryptions of `m`). If `∑_m p_m r_{m,f(m)} > p_E + ε` with `ε > 0`, and `μ ∈ M`, then the set
`M̄ = {m ∈ M | |r_{m,v} − r_{μ,v}| > ε²/10 for some v ∈ V}` has `∑_{m ∈ M̄} p_m > ε/10`. -/
theorem lemma_B {α V : Type} (M : Finset α) (p : α → ℝ) (hp0 : ∀ m ∈ M, 0 ≤ p m)
    (hp1 : ∑ m ∈ M, p m = 1) (f : α → V) (r : α → V → ℝ) (hr0 : ∀ m v, 0 ≤ r m v)
    (hr1 : ∀ (m : α) (T : Finset V), ∑ v ∈ T, r m v ≤ 1) (pE : ℝ)
    (hpE : ∀ v : V, ∑ m ∈ M.filter (fun m => f m = v), p m ≤ pE) (ε : ℝ) (hε : 0 < ε)
    (μ : α) (hμ : μ ∈ M) (hsucc : ∑ m ∈ M, p m * r m (f m) > pE + ε) :
    ∑ m ∈ M.filter (fun m => ∃ v : V, |r m v - r μ v| > ε ^ 2 / 10), p m > ε / 10 := by sorry

end GMProbEnc
