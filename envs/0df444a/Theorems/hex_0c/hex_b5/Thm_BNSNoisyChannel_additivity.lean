-- Prove2me | Theorems.hex_0c.hex_b5.Thm_BNSNoisyChannel_additivity
-- name    : BNSNoisyChannel.additivity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:08.334778+00:00
-- url     : https://prove2.me/theorems/0cb5cfa6-7b89-5b4f-a17a-c211b83e3d25
-- title:
--   Theorem (additivity for independent channels), Eq. (7.28) — $I(\rho_1\otimes\cdots\otimes\rho_n,\mathcal E_1\otimes\cdots\otimes\mathcal E_n)=\sum_iI(\rho_i,\mathcal E_i)$
-- statement:
--   Let $\mathcal E_1,\dots,\mathcal E_n$ be quantum operations, $\mathcal E_i$ from $\mathbb C^{a_i}$ to $\mathbb C^{b_i}$, and $\rho_1,\dots,\rho_n$ density operators with $\operatorname{tr}\mathcal E_i(\rho_i)>0$. Then
--   $$I(\rho_1\otimes\cdots\otimes\rho_n,\ \mathcal E_1\otimes\cdots\otimes\mathcal E_n)=\sum_{i=1}^nI(\rho_i,\mathcal E_i).$$
--
--   Differences from the source:
--   - encoding: I(rho_i, E_i) for quantum operations → hypotheses tr E_i(rho_i) > 0; reason: (7.3) divides by these traces; the hypotheses exclude only undefined cases
--   - encoding: E_1 ⊗ ... ⊗ E_n on H_1 ⊗ ... ⊗ H_n → a Fin n-indexed family; the tensor product of operations is defined on the operator basis of the space indexed by (i : Fin n) → a i; reason: the standard identification of the n-fold tensor product; same instances
--   - generalization: E_i acting on H_i with output of the same dimension (convention, p. 3) → E_i from C^{a_i} to an arbitrary finite output space C^{b_i}; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Theorem (additivity for independent channels), p. 11

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII B, Theorem (additivity for independent channels), Eq. (7.28), p. 11: for quantum
operations `E₁, …, Eₙ` (`Eᵢ` from `ℂ^{aᵢ}` to `ℂ^{bᵢ}`) and density operators `ρ₁, …, ρₙ` with
`tr Eᵢ(ρᵢ) > 0`, `I(ρ₁ ⊗ ⋯ ⊗ ρₙ, E₁ ⊗ ⋯ ⊗ Eₙ) = Σᵢ I(ρᵢ, Eᵢ)`. -/
theorem additivity (n : ℕ) {a b : Fin n → Type} [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)]
    [∀ i, Fintype (b i)] [∀ i, DecidableEq (b i)] (E : ∀ i, Op (a i) (b i))
    (hE : ∀ i, IsQuantumOperation (E i)) (ρ : ∀ i, Matrix (a i) (a i) ℂ)
    (hρ : ∀ i, IsDensity (ρ i)) (hpos : ∀ i, 0 < (E i (ρ i)).trace.re) :
    coherentInfo (piTensorState ρ) (piTensorOp E) = ∑ i, coherentInfo (ρ i) (E i) := by sorry

end BNSNoisyChannel
