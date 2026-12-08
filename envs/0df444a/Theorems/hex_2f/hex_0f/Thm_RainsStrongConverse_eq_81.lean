-- Prove2me | Theorems.hex_2f.hex_0f.Thm_RainsStrongConverse_eq_81
-- name    : RainsStrongConverse.eq_81
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:07.006651+00:00
-- url     : https://prove2.me/theorems/2f0ff78c-b15b-59ba-8cd4-3d1f2ae81c08
-- title:
--   Eq. (81) — the hierarchy $I_c\le\lim_\ell\frac1\ell I_c(\mathcal N^{\otimes\ell})=Q\le Q^\dagger\le Q^\dagger_{pp}\le\inf_\ell\frac1\ell R(\mathcal N^{\otimes\ell})\le R$
-- statement:
--   For every quantum channel $\mathcal N$ the limit $\lim_{\ell\to\infty}\frac1\ell I_c(\mathcal N^{\otimes\ell})$ exists and
--   $$I_c(\mathcal N)\le\lim_{\ell\to\infty}\frac1\ell I_c(\mathcal N^{\otimes\ell})=Q(\mathcal N)\le Q^\dagger(\mathcal N)\le Q^\dagger_{pp}(\mathcal N)\le\inf_{\ell\ge1}\frac1\ell R(\mathcal N^{\otimes\ell})\le R(\mathcal N).$$
--
--   Differences from the source:
--   - reading: lim_{ℓ→∞} (1/ℓ) I_c(N^{⊗ℓ}) used as a value → the existence of the limit L (in EReal) is part of the conclusion; reason: the printed chain presupposes the limit; stating its existence makes the chain meaningful rather than assuming it
--   - encoding: inf over ℓ ≥ 1 → ⨅ over ℓ : ℕ with 1 ≤ ℓ in EReal; reason: same instances
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
--   - encoding: auxiliary systems Ã, B̃ of arbitrary dimension chosen by the code → Ã = ℂ^{ta}, B̃ = ℂ^{tb} with ta, tb ∈ ℕ chosen by the code; reason: every finite system is some ℂ^k up to relabelling; same codes
--   - encoding: a fixed maximally entangled state Φ of Schmidt rank M → the standard-basis vector M^{-1/2} Σ_x |x⟩|x⟩; reason: any fixed choice differs by a local unitary, which an LO or LOCC decoder absorbs; same capacities
--   - reading: LOCC operations, defined only by citation of [37], [38] → finite-round LOCC: the closure of one-way rounds (finite instrument on one side, conditioned channel on the other) under composition; reason: the paper gives no definition; this is the standard finite-round class of [37], [38]
--   - encoding: code sequences {C_n}_{n∈ℕ}, ℕ = {1, 2, …} → code sequences indexed by all n ∈ ℕ including 0; reason: the n = 0 term never affects a liminf or a limit; same rates and conclusions
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Eq. (81) (Section V, p. 9), p. 9

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Eq. (81) (Section V, p. 9): for every channel `N`, the limit
`lim_{ℓ→∞} (1/ℓ) I_c(N^{⊗ℓ})` exists and
`I_c(N) ≤ lim_ℓ (1/ℓ) I_c(N^{⊗ℓ}) = Q(N) ≤ Q†(N) ≤ Q†_pp(N) ≤ inf_{ℓ≥1} (1/ℓ) R(N^{⊗ℓ}) ≤ R(N)`. -/
theorem eq_81 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (N : QMap a b) (hN : IsCPTP N) :
    ∃ L : EReal,
      Tendsto (fun ℓ : ℕ => (((1 : ℝ) / ℓ : ℝ) : EReal) * coherentInfo (tensorPow N ℓ)) atTop
        (𝓝 L) ∧
      coherentInfo N ≤ L ∧ L = Q N ∧ Q N ≤ Qdag N ∧ Qdag N ≤ Qdagpp N ∧
      Qdagpp N ≤ (⨅ (ℓ : ℕ) (_ : 1 ≤ ℓ), (((1 : ℝ) / ℓ : ℝ) : EReal) * rainsInfo (tensorPow N ℓ)) ∧ (⨅ (ℓ : ℕ) (_ : 1 ≤ ℓ), (((1 : ℝ) / ℓ : ℝ) : EReal) * rainsInfo (tensorPow N ℓ)) ≤ rainsInfo N := by sorry

end RainsStrongConverse
