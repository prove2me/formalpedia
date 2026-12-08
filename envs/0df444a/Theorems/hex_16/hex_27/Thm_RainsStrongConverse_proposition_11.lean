-- Prove2me | Theorems.hex_16.hex_27.Thm_RainsStrongConverse_proposition_11
-- name    : RainsStrongConverse.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:42.130379+00:00
-- url     : https://prove2.me/theorems/162764ed-e5b8-5a9d-bf0b-49ed2ec35ddc
-- title:
--   Proposition 11 — $Q_{pp}(\mathcal N)=Q^\dagger_{pp}(\mathcal N)=(1-p)\log|A|$ for the erasure channel
-- statement:
--   Let $\mathcal N$ be the erasure channel (100) with erasure probability $p\in[0,1]$ on an input system $A$. Then
--   $$Q_{pp}(\mathcal N)=Q^\dagger_{pp}(\mathcal N)=(1-p)\log|A| .$$
--
--   Differences from the source:
--   - encoding: B containing an isometric embedding of A and a state |e⟩ orthogonal to it → B = A ⊕ ℂ|e⟩ (indices of A plus one flag), the canonical embedding; reason: any other isometric embedding is unitarily equivalent on the output and leaves Q_pp and Q†_pp unchanged
--   - encoding: an input system A (a Hilbert space) → A with |A| ≥ 1 (Nonempty a); reason: a zero-dimensional input has no states and log|A| is undefined; this only excludes an undefined case
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: auxiliary systems Ã, B̃ of arbitrary dimension chosen by the code → Ã = ℂ^{ta}, B̃ = ℂ^{tb} with ta, tb ∈ ℕ chosen by the code; reason: every finite system is some ℂ^k up to relabelling; same codes
--   - encoding: a fixed maximally entangled state Φ of Schmidt rank M → the standard-basis vector M^{-1/2} Σ_x |x⟩|x⟩; reason: any fixed choice differs by a local unitary, which an LO or LOCC decoder absorbs; same capacities
--   - reading: LOCC operations, defined only by citation of [37], [38] → finite-round LOCC: the closure of one-way rounds (finite instrument on one side, conditioned channel on the other) under composition; reason: the paper gives no definition; this is the standard finite-round class of [37], [38]
--   - encoding: code sequences {C_n}_{n∈ℕ}, ℕ = {1, 2, …} → code sequences indexed by all n ∈ ℕ including 0; reason: the n = 0 term never affects a liminf or a limit; same rates and conclusions
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Proposition 11, p. 10

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes
import Definitions.hex_d3.hex_9c.Def_RainsStrongConverse_Examples
open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Proposition 11 (p. 10): for the erasure channel (100) with erasure
probability `p ∈ [0,1]` on a (nonzero) input system `A`,
`Q_pp(N) = Q†_pp(N) = (1 − p) log |A|`. -/
theorem proposition_11 {a : Type} [Fintype a] [DecidableEq a] [Nonempty a] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Qpp (erasureChannel (a := a) p) = (((1 - p) * Real.logb 2 (Fintype.card a) : ℝ) : EReal) ∧
      Qdagpp (erasureChannel (a := a) p) =
        (((1 - p) * Real.logb 2 (Fintype.card a) : ℝ) : EReal) := by sorry

end RainsStrongConverse
