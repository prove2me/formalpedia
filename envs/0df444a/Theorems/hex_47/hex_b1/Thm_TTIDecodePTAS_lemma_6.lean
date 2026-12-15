-- Prove2me | Theorems.hex_47.hex_b1.Thm_TTIDecodePTAS_lemma_6
-- name    : TTIDecodePTAS.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:37.96222+00:00
-- url     : https://prove2.me/theorems/47b10b70-73ee-56c7-9266-687b5605ad05
-- title:
--   Lemma 6 — buffers of other segments meet a level-$i$ segment in at most $A$ vertices
-- statement:
--   Let $L=s_0 2^{i_0}$ with $s_0\ge3$, fix any shifted dissection, and use buffers $B_T$ of width two. There is a constant $A$, independent of $s_0$, $L$, the shift and the segment, such that for every line segment $T$ of level $i$:
--
--   1. if $T'\ne T$ is a line segment of level at least $i$, then $(B_{T'}\setminus T')\cap T=\emptyset$;
--   2. $$\Bigl|\Bigl(\bigcup_{T':\,\operatorname{level}(T')<i}(B_{T'}\setminus T')\Bigr)\cap T\Bigr|\le A.$$
--
--   Buffers of shorter segments never reach a longer one, and buffers of longer segments touch a shorter one only near its endpoints. This is what keeps patching and rerouting local in the Structure Theorem.
--
--   Differences from the source:
--   - generalization: L and s₀ powers of two, A chosen after s₀ → L = s₀·2^{i₀} with any s₀ ≥ 3, one A for all s₀; reason: the printed case is an instance, and the proof's A (four vertices) does not depend on s₀
--   - encoding: |…| ≤ A counted in qubits (A = 4q) → counted in vertices; reason: the qubit count is q times the vertex count, so the existential constants correspond
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Lemma 6, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

namespace TTIDecodePTAS

open Finset

open Classical in
/-- **Lemma 6** (p. 11). There is a constant `A` such that for every `s₀ ≥ 3`, every dissection of
`L = s₀ 2^{i₀}` with every shift, and every level-`i` line segment `T` (buffers of width two):
1. if `T′ ≠ T` is a segment of level at least `i`, then `(B_{T′} ∖ T′) ∩ T = ∅`;
2. `|(⋃_{T′ : level(T′) < i} (B_{T′} ∖ T′)) ∩ T| ≤ A` (counted in vertices). -/
theorem lemma_6 : ∃ A : ℕ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
    ∀ D : Shift, D.Valid s0 i0 → ∀ T : Seg, T.Valid i0 →
      (∀ T' : Seg, T'.Valid i0 → T' ≠ T → T.lev ≤ T'.lev →
        Disjoint (buffer (L := L) 2 s0 i0 D T' \ segVerts (L := L) s0 i0 D T') (segVerts (L := L) s0 i0 D T)) ∧
      ((segVerts (L := L) s0 i0 D T).filter (fun v => ∃ T' : Seg, T'.Valid i0 ∧ T'.lev < T.lev ∧
          v ∈ buffer (L := L) 2 s0 i0 D T' \ segVerts (L := L) s0 i0 D T')).card ≤ A := by sorry

end TTIDecodePTAS
