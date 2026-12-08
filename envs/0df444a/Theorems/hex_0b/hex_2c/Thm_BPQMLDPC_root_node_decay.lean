-- Prove2me | Theorems.hex_0b.hex_2c.Thm_BPQMLDPC_root_node_decay
-- name    : BPQMLDPC.root_node_decay
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:23.718527+00:00
-- url     : https://prove2.me/theorems/0b2c43d1-979b-5307-87b6-9a9189257d45
-- title:
--   Root-node decay bound — one-step bound on $P^{L,\gamma,\eta}_{\rm err}$ and $P^{L,\gamma,\eta}_{\rm err}(W_{\ell_0+s})\le A_Le^{-\beta_L(d_\eta-1)^s}$
-- statement:
--   Let $q$ be prime, $L,P$ finitely supported node-perspective degree distributions with edge perspectives $\eta,\gamma$, and $W$ a symmetric $q$-ary PSC. Then
--   1. for every $t$, $P^{L,\gamma,\eta}_{\rm err}(W_{t+1})\le(q-1)F(W)\sum_{i\ge1}L_i\big[\gamma(1+(q-1)F_{\gamma,\eta}(W_t))-1\big]^{i-1}$;
--   2. if $d_\eta\ge3$ and $W\in\mathrm{Reg}_{\rm BPQM}(\gamma,\eta)$, there are $A_L,\beta_L>0$ and an integer $\ell_0$ with $P^{L,\gamma,\eta}_{\rm err}(W_{\ell_0+s})\le A_L\exp(-\beta_L(d_\eta-1)^s)$ for every $s\ge0$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: finite-support degree distributions → finitely supported `ℕ →₀ ℝ`, nonnegative, summing to one, no mass at degree 0 (`IsDegDist`); reason: L(x) = Σ_{i≥1} L_i x^i with L(1) = 1 (p. 31); every edge-perspective η arises from some L
--   - encoding: Perr(W) of a heralded mixture / tree channel → `optErr`, 1 − the supremum over all POVMs of the uniform-prior success probability; reason: Lemma 18 identifies the paper's Perr with the optimal error, attained by the PGM
--   - reading: check nodes of degree j = 1 (allowed: P(x) = Σ_{j≥1} P_j x^j, p. 31) for which the p. 18 check recursion is not defined → the p. 18 formula applied with j = 1, i.e. the operator q·1{c = 0} (fidelity 0, optimal error 0); reason: the paper counts q^{j−2} admissible tuples, which presumes j ≥ 2; applying its formula literally is the only reading available, and when γ_1 = 0 nothing changes
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Appendix A.2, p. 35

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Appendix A.2, p. 35 (root-node decay bound): for the root-perspective
error `P^{L,γ,η}_err(W_t)`, (a) for every `t`,
`P^{L,γ,η}_err(W_{t+1}) ≤ (q − 1)F(W) Σ_{i≥1} L_i [γ(1 + (q − 1)F_{γ,η}(W_t)) − 1]^{i−1}`; (b) if
`d_η ≥ 3` and `W ∈ Reg_BPQM(γ, η)`, there are `A_L, β_L > 0` and an integer `ℓ_0` with
`P^{L,γ,η}_err(W_{ℓ_0+s}) ≤ A_L exp(−β_L (d_η − 1)^s)` for every `s ≥ 0`. Here `η, γ` are the
edge-perspective distributions of `L, P`. -/
theorem root_node_decay {q : ℕ} [NeZero q] (hq : q.Prime) (L P : ℕ →₀ ℝ) (hL : IsDegDist L)
    (hP : IsDegDist P) {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) :
    (∀ t : ℕ, rootErr L (edgeDist L) (edgeDist P) ψ (t + 1) ≤
      ((q : ℝ) - 1) * chanFid (pureChan ψ) * L.sum (fun i v => v *
        (genPoly (edgeDist P) (1 + ((q : ℝ) - 1) * irrFid (edgeDist L) (edgeDist P) ψ t) - 1) ^
          (i - 1))) ∧
    (3 ≤ minDeg (edgeDist L) → RegBPQMIrr (edgeDist L) (edgeDist P) ψ →
      ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ ∃ ℓ₀ : ℕ, ∀ s : ℕ,
        rootErr L (edgeDist L) (edgeDist P) ψ (ℓ₀ + s) ≤
          A * Real.exp (-β * ((minDeg (edgeDist L) : ℝ) - 1) ^ s)) := by sorry

end BPQMLDPC
