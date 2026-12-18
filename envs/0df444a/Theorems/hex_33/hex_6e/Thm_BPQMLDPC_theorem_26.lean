-- Prove2me | Theorems.hex_33.hex_6e.Thm_BPQMLDPC_theorem_26
-- name    : BPQMLDPC.theorem_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:52.10118+00:00
-- url     : https://prove2.me/theorems/336e9b3e-e76a-5b87-8d75-e577d9cba192
-- title:
--   Theorem 26 — $F_{t+1}\le F(W)((1+(q-1)F_t)^{d_c-1}-1)^{d_v-1}$ and double-exponential decay $P_{\ell+s}\le Ae^{-\beta(d_v-1)^s}$
-- statement:
--   Let $q$ be prime, $d_v\ge3$, $d_c\ge2$ and $W$ a symmetric $q$-ary PSC, with $F_t$, $P_t$ the average fidelity and symbol-error probability on the $(d_v,d_c)$-regular computation tree. For every $t$,
--   $$F_{t+1}\le F(W)\big((1+(q-1)F_t)^{d_c-1}-1\big)^{d_v-1}.$$
--   Moreover, if $W\in\mathrm{Reg}_{\rm BPQM}(d_v,d_c)$, there are constants $A,\beta>0$ and an integer $\ell\ge0$ such that for every $s\ge0$
--   $$P_{\ell+s}\le A\exp\big(-\beta(d_v-1)^s\big)$$
--   (Eq. (17); the exponent is the double exponential $(d_v-1)^s$).
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: Perr(W) of a heralded mixture / tree channel → `optErr`, 1 − the supremum over all POVMs of the uniform-prior success probability; reason: Lemma 18 identifies the paper's Perr with the optimal error, attained by the PGM
--   - generalization: (d_v, d_c)-regular tree under the standing assumption d_v < d_c → every d_c ≥ 2; reason: the theorem and its proof concern the computation tree only; every source instance (3 ≤ d_v < d_c) satisfies the Lean hypotheses
--   - encoding: constants A, β, ℓ → ∃ A > 0, β > 0, ℓ : ℕ after W is fixed; reason: the proof chooses them from W (p. 25)
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Theorem 26, p. 24

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Theorem 26 (Double-exponential decay on a regular tree), p. 24: for the
`(d_v, d_c)`-regular computation tree with `d_v ≥ 3`,
`F_{t+1} ≤ F(W)((1 + (q − 1)F_t)^{d_c−1} − 1)^{d_v−1}` for every `t`; and if
`W ∈ Reg_BPQM(d_v, d_c)` there are `A, β > 0` and an integer `ℓ ≥ 0` with
`P_{ℓ+s} ≤ A exp(−β (d_v − 1)^s)` for every `s ≥ 0` (Eq. (17)). -/
theorem theorem_26 {q : ℕ} [NeZero q] (hq : q.Prime) {dv dc : ℕ} (hdv : 3 ≤ dv) (hdc : 2 ≤ dc)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) :
    (∀ t : ℕ, regFid dv dc ψ (t + 1) ≤
      chanFid (pureChan ψ) * ((1 + ((q : ℝ) - 1) * regFid dv dc ψ t) ^ (dc - 1) - 1) ^ (dv - 1)) ∧
    (RegBPQM dv dc ψ → ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ ∃ ℓ : ℕ, ∀ s : ℕ,
      regErr dv dc ψ (ℓ + s) ≤ A * Real.exp (-β * ((dv : ℝ) - 1) ^ s)) := by sorry

end BPQMLDPC
