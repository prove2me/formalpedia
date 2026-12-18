-- Prove2me | Theorems.hex_41.hex_16.Thm_BPQMLDPC_lemma_24
-- name    : BPQMLDPC.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:23.010831+00:00
-- url     : https://prove2.me/theorems/411673af-695f-50a0-be26-6507b4e8c65f
-- title:
--   Lemma 24 — the bit- and check-node fidelity bounds with nonzero multiplication factors on the inputs
-- statement:
--   Let $q$ be prime, $W_1,W_2\in M_q$ and $a,b\in\mathbb F_q\setminus\{0\}$. With the multiplication node applied to the channels,
--   $$F\big(W_1^{(a)}\circledast W_2^{(b)}\big)\le(q-1)F(W_1)F(W_2),\qquad F\big(W_1^{(a)}\boxplus W_2^{(b)}\big)\le F(W_1)+F(W_2)+(q-1)F(W_1)F(W_2).$$
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: the multiplication node applied to every PSC component of each heralded mixture → `mulChan W a`, i.e. W^{(a)}(l) = W(a^{-1} l), applied to the whole channel; reason: for W = V W_H V† this is V(Σ_x p_x W_x^{(a)}(l) ⊗ |x⟩⟨x|)V†, the componentwise multiplication
--   - encoding: W_1, W_2 ∈ M_q → `InMq W_i`: isometrically equivalent to a heralded mixture of symmetric PSCs; reason: Definition 17
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 24, p. 23

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Lemma 24, p. 23: for `W₁, W₂ ∈ M_q` and all `a, b ∈ [q] ∖ {0}`, with the
multiplication node applied to every PSC component of each heralded mixture,
`F(W₁^{(a)} ⊛ W₂^{(b)}) ≤ (q − 1)F(W₁)F(W₂)` and
`F(W₁^{(a)} ⊞ W₂^{(b)}) ≤ F(W₁) + F(W₂) + (q − 1)F(W₁)F(W₂)`. -/
theorem lemma_24 {q : ℕ} [NeZero q] (hq : q.Prime) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : InMq W₁) (h₂ : InMq W₂) (a b : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) :
    chanFid (bitComb (mulChan W₁ a) (mulChan W₂ b)) ≤
        ((q : ℝ) - 1) * chanFid W₁ * chanFid W₂ ∧
      chanFid (checkComb (mulChan W₁ a) (mulChan W₂ b)) ≤
        chanFid W₁ + chanFid W₂ + ((q : ℝ) - 1) * chanFid W₁ * chanFid W₂ := by sorry

end BPQMLDPC
