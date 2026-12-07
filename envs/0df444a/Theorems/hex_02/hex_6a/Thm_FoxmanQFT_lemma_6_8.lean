-- Prove2me | Theorems.hex_02.hex_6a.Thm_FoxmanQFT_lemma_6_8
-- name    : FoxmanQFT.lemma_6_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:47.817338+00:00
-- url     : https://prove2.me/theorems/026afc9d-bead-5d86-a65a-e25f0cffcb78
-- title:
--   Lemma 6.8 — contraction extension for $B_{r,r}(d)$
-- statement:
--   There are absolute constants $C,k$ such that for $B=B_{r-1,r-1}(d)\subseteq A=B_{r,r}(d)$ (paper's basis, $\delta=d^{-1/2}|A|\le1/2$), with $f_r$ the contraction of the columns $r$ and $2r$, the map
--   $$F\big(\widetilde{\mathrm{FT}}_B|D\rangle\big)=\widetilde{\mathrm{FT}}_A|Df_r\rangle\qquad(D\in\mathcal D(B),\ \mathrm{pn}(D)=0)\qquad\text{(6.54)}$$
--   is implemented up to operator norm error $C|A|^k\delta$ by
--   $$\tilde F|(\varnothing,\varnothing),P,Q\rangle=|(\varnothing,\varnothing),P\circ(\square,\varnothing)\circ(\varnothing,\varnothing),Q\circ(\square,\varnothing)\circ(\varnothing,\varnothing)\rangle.\qquad\text{(6.55)}$$
--
--   Differences from the source:
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with absolute C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need (Lemma A.4 needs ε < 1); the paper's O-bounds are asymptotic in it
--   - reading: `the isometry F(...)` defined on Fourier states of basis elements → the linear map on the span of these states given by the displayed values, error measured on that span as ‖F̃v − Fv‖₂ ≤ η‖v‖₂ for every linear combination v; reason: F is defined only on these states and is not asserted to be an isometry
--   - reading: F̃ given on the states |(∅,∅),P,Q⟩ → F̃ = 0 on the other states; reason: as in Lemma 6.7
--   - encoding: the members of a chain on their own columns → all members inside n columns, missing columns being vertical strands; pn(D) = 0 in B_k ↔ pn = (number of strands) in n columns; reason: an isomorphic copy; scales and Fourier norms agree (n − cc(D) is unchanged by adding strands)
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
--   - generalization: B_{r,s}(d) in the paper's orthogonal form along (5.24), with the matrix entries (D.12)–(D.15) → every orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`), no sign condition; reason: the statement does not depend on the phase of a path vector, and the paper's walled basis, whatever its phases, is one such basis (Appendix D.2, p. 60, does not fix the phases along (5.24))
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.8, p. 46

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma 6.8 (arXiv:2605.05337v2, p. 46). There are absolute constants `C, k` such that for
`B = B_{r-1,r-1}(d) ⊆ A = B_{r,r}(d)` (written with `r + 1` in place of `r`; paper's basis along the
chain (5.24); `d` in the semisimple range; regime `δ = d^{-1/2} |A| ≤ 1/2`): the map
`F(F̃T_B|D⟩) = F̃T_A|D f_r⟩` (6.54), `f_r` the contraction of the columns `r` and `2r`, for the
diagrams `D ∈ B` with `pn(D) = 0` (inside `B_{r,r}(d)`: propagating number `2`), extended linearly,
is implemented up to operator norm error `C |A|^k δ` by
`F̃|(∅,∅), P, Q⟩ = |(∅,∅), P∘(□,∅)∘(∅,∅), Q∘(□,∅)∘(∅,∅)⟩` (6.55). -/
theorem lemma_6_8 :
    ∃ (C : ℝ) (k : ℕ), ∀ (r d : ℕ), (r + 1 + (r + 1)) < d + 2 →
      (Nat.card (walledLevel (r + 1) (r + 1 + (r + 1)) (r + 1 + (r + 1))) : ℝ) / Real.sqrt d ≤ 1 / 2 →
      ∀ G : ChainGT (r + 1 + (r + 1)) (walledLevel (r + 1) (r + 1 + (r + 1))) d (walledBratteli (r + 1) (r + 1 + (r + 1))),
        IsWalledOrthoBasis G →
      ∀ (f : {D : walledLevel (r + 1) (r + 1 + (r + 1)) (2 * r) // pn D.1 = 2} → walledLevel (r + 1) (r + 1 + (r + 1)) (r + 1 + (r + 1))),
        (∀ D, (f D).1 = comp D.1.1 (contrGen (r + 1 + (r + 1)) (r + 1) (2 * r + 2))) →
      ∀ c : {D : walledLevel (r + 1) (r + 1 + (r + 1)) (2 * r) // pn D.1 = 2} → ℂ,
        vnorm (extendEmpty (G.F (r + 1 + (r + 1)) le_rfl) (G.F (2 * r) (by omega)) pairSize (by omega) *ᵥ
            combo ((G.F (2 * r) (by omega)).FTtilde (diagBasis (walledLevel (r + 1) (r + 1 + (r + 1)) (2 * r)) d))
              c (fun D => D.1) -
          combo ((G.F (r + 1 + (r + 1)) le_rfl).FTtilde (diagBasis (walledLevel (r + 1) (r + 1 + (r + 1)) (r + 1 + (r + 1))) d)) c f) ≤
        C * (Nat.card (walledLevel (r + 1) (r + 1 + (r + 1)) (r + 1 + (r + 1))) : ℝ) ^ k *
          ((Nat.card (walledLevel (r + 1) (r + 1 + (r + 1)) (r + 1 + (r + 1))) : ℝ) / Real.sqrt d) *
          vnorm (combo ((G.F (2 * r) (by omega)).FTtilde
            (diagBasis (walledLevel (r + 1) (r + 1 + (r + 1)) (2 * r)) d)) c (fun D => D.1)) := by sorry

end FoxmanQFT
