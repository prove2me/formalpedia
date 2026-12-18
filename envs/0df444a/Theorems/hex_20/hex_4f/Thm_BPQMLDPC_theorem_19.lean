-- Prove2me | Theorems.hex_20.hex_4f.Thm_BPQMLDPC_theorem_19
-- name    : BPQMLDPC.theorem_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:24.153379+00:00
-- url     : https://prove2.me/theorems/204f1dd5-a5e3-514b-a574-6b2485a0e490
-- title:
--   Theorem 19 — closure of exact BPQM on trees: messages stay in $M_q$ and the transported PGM is optimal
-- statement:
--   Let $q$ be prime. Consider any channel produced by exact BPQM on a tree factor graph: starting from leaf channels in $M_q$ and applying finitely many check-node updates $W_1\boxplus W_2$, bit-node updates $W_1\circledast W_2$ (on disjoint registers) and multiplication nodes $W^{(a)}$, $a\neq0$. Then the channel belongs to $M_q$; more precisely it equals $VW_HV^\dagger$ for a heralded mixture $W_H$ in canonical form and a map $V$ isometric on the support of $W_H$, and the PGM transported through $V$, $\{V(\Pi_j\otimes I)V^\dagger\}$ completed off the support, is a POVM whose success probability is the optimal one. So the PGM applied to the root PSC register is optimal for estimating the symbol.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: tree factor graph whose local updates are the check, bit and multiplication node updates composed finitely many times → the inductive predicate `IsBPQMTree` (leaves in M_q; nodes `checkComb`, `bitComb` on tensor-product registers, `mulChan` with a ≠ 0); reason: a tree computation is exactly a finite composition in which the two inputs of a binary update occupy disjoint registers
--   - encoding: isometric equivalence (Definition 2) → partial isometry V, isometric on the support of the canonical W_H; reason: Definition 2 read on the output support
--   - reading: applying the PGM to the quantum state of the root variable node is optimal → the PGM of the canonical form transported through V attains `optSucc` of the channel; reason: this is Lemma 18's last sentence, which the proof of Theorem 19 invokes (p. 14)
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Theorem 19, p. 13

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Theorem 19 (Closure of BPQM on trees), p. 13: every message produced by
exact BPQM on a tree factor graph — check-node, bit-node and multiplication-node updates composed
finitely many times from leaf messages in `M_q` — belongs to `M_q`; and for the selected symbol,
the PGM applied to the PSC register of its canonical heralded form (transported through the
isometry) is an optimal measurement. -/
theorem theorem_19 {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (hW : IsBPQMTree W) :
    InMq W ∧
      ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (p : X → ℝ) (lam : X → ZMod q → ℝ)
        (V : Matrix ι (ZMod q × X) ℂ),
        IsProbVec p ∧ (∀ x, IsEigenListVec (lam x)) ∧ V * Vᴴ * V = V ∧
          (∀ j, Vᴴ * V * canonHerald p lam j = canonHerald p lam j) ∧
          (∀ j, W j = V * canonHerald p lam j * Vᴴ) ∧
          IsPOVMq (pgmTransported V) ∧ succProb (pgmTransported V) W = optSucc W := by sorry

end BPQMLDPC
