-- Prove2me | Theorems.hex_3f.hex_2c.Thm_BPQMLDPC_lemma_10
-- name    : BPQMLDPC.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:28.826016+00:00
-- url     : https://prove2.me/theorems/3f2c4c1f-beff-55e8-9dd8-5058143538a4
-- title:
--   Lemma 10 — $F(W)^2/4\le P_{\rm err}(W)\le\min((q-1)F(W),1-1/q)$ for a symmetric PSC
-- statement:
--   Let $q$ be prime and $W:u\mapsto|\psi_u\rangle\langle\psi_u|$ a symmetric $q$-ary pure-state channel (unit states, circulant Gram matrix) on any finite-dimensional output space. With $F(W)$ the channel fidelity and $P_{\rm err}(W)$ the error probability of the pretty good measurement for the uniform prior,
--   $$\frac{F(W)^2}{4}\le P_{\rm err}(W)\le\min\Big((q-1)F(W),\,1-\frac1q\Big).$$
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: symmetric PSC with Gram first row [1, g_1, …, g_{q−1}] → `IsSymPSC ψ`: unit vectors ψ_u in `EuclideanSpace ℂ ι` with circulant Gram matrix; reason: the leading 1 records ‖ψ_u‖ = 1; same channels
--   - encoding: Perr(W) → `pgmErr (pureChan ψ)`, the PGM error; reason: p. 7 defines Perr(W) of a symmetric PSC as the PGM error (Lemma 9)
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 10, p. 7

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Lemma 10, p. 7: for a symmetric q-ary PSC `W : u ↦ |ψ_u⟩⟨ψ_u|` (unit
states, circulant Gram matrix with first row `[1, g_1, …, g_{q−1}]`), the PGM error `Perr(W)` and
the channel fidelity `F(W)` satisfy `F(W)²/4 ≤ Perr(W) ≤ min((q − 1)F(W), 1 − 1/q)`. -/
theorem lemma_10 {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) :
    chanFid (pureChan ψ) ^ 2 / 4 ≤ pgmErr (pureChan ψ) ∧
      pgmErr (pureChan ψ) ≤ min (((q : ℝ) - 1) * chanFid (pureChan ψ)) (1 - 1 / (q : ℝ)) := by sorry

end BPQMLDPC
