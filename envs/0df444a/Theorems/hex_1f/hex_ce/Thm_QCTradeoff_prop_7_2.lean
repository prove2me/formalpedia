-- Prove2me | Theorems.hex_1f.hex_ce.Thm_QCTradeoff_prop_7_2
-- name    : QCTradeoff.prop_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:33.414964+00:00
-- url     : https://prove2.me/theorems/1fcefc21-308e-5f13-a76b-2643f2f50634
-- title:
--   Proposition 7.2 — $S(E)=\chi(F^{BC})$ iff the extension is constant on irreducible blocks (corrected: a zero-weight label forms its own block)
-- statement:
--   Let $E=\bigcup_la_lE_l$ be a decomposition of the valid pure-state ensemble $E$ into orthogonal irreducible subensembles, in which no label of weight $p_i=0$ shares its block with another label (in particular, any ensemble with all $p_i>0$), $E_l=\{|\phi_{il}\rangle,p_{i|l}\}$, and let $F^{BC}=\{\phi_{il}^B\otimes\omega_{il}^C,a_lp_{i|l}\}$ be a bipartite extension of $E$ by density matrices $\omega_{il}$. Then $S(E)=\chi(F^{BC})$ if and only if $\omega_{il}=\omega_{jl}$ for all $i,j$ and $l$.
--
--   Differences from the source:
--   - correction: weights a_l p_{i|l} ≥ 0 (no positivity stated) → hypothesis: a label i with p_i = 0 is the only label in its block (every ensemble with all p_i > 0 satisfies it); reason: the proof assumes "all p_i > 0" (Appendix A.5, p. 47); a zero-weight state that shares a block with another label can carry any ω without changing χ, so "only if" fails exactly in that case. Counterexample: E = {|0⟩ (p = 1), |+⟩ (p = 0)}, one irreducible block, ω_1 = |0⟩⟨0|, ω_2 = |1⟩⟨1|: χ(F) = S(E) = 0 but ω_1 ≠ ω_2. A zero-weight label alone in its block is orthogonal to every other state and the conclusion puts no condition on its ω, so the printed claim holds there and is kept
--   - generalization: ω^C_il, states on the classical register C of Section 7 → arbitrary density matrices on any finite system C; reason: the proof (Appendix A.5) treats general σ_i; classical (diagonal) ω are a special case
--   - encoding: decomposition E = ∪_l a_l E_l with labels il → a block map blk : ι → Λ, orthogonal across blocks and irreducible within (Eq. (118)); a_l p_{i|l} = p_i; reason: same decomposition written on the labels
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 7.2, p. 32

import Mathlib
import Definitions.hex_a1.hex_6d.Def_QCTradeoff_Blind

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace QCTradeoff

/-- **Proposition 7.2** (arXiv:quant-ph/0204038v1, p. 32; corrected: a zero-weight label forms a block
of its own). Let `E = ⋃_l a_l E_l` be a decomposition of the valid pure-state ensemble `E` into
orthogonal irreducible subensembles (`blk i` is the block of label `i`), in which no label of weight
`p_i = 0` shares its block with another label (in particular, every ensemble with all `p_i > 0`), and let
`F^{BC} = {ϕ_i^B ⊗ ω_i^C, p_i}` be a bipartite extension by density matrices `ω_i`. Then
`S(E) = χ(F^{BC})` if and only if `ω_i = ω_j` whenever `i` and `j` lie in the same block. -/
theorem prop_7_2 {ι H C Λ : Type} [Fintype ι] [Fintype H] [DecidableEq H] [Fintype C]
    [DecidableEq C] (E : Ensemble ι H) (hE : E.IsValid) (blk : ι → Λ)
    (hdec : IsOrthIrredDecomp E.ψ blk) (hzero : ∀ i j, E.p i = 0 → blk i = blk j → i = j)
    (ω : ι → Matrix C C ℂ) (hω : ∀ i, IsDensity (ω i)) :
    E.entropy = extHolevo E ω ↔ ∀ i j, blk i = blk j → ω i = ω j := by sorry

end QCTradeoff
