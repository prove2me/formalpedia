-- Prove2me | Theorems.hex_10.hex_52.Thm_BNSNoisyChannel_register_map
-- name    : BNSNoisyChannel.register_map
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:54.271228+00:00
-- url     : https://prove2.me/theorems/1052df09-8434-576b-9dec-409630412ca7
-- title:
--   Eq. (11.28) — the register map $\mathcal M(X)=\sum_m\mathcal N_m(X)\otimes|m\rangle\langle m|$ has $I(\rho,\mathcal M)=\sum_mp_mI(\rho,\mathcal N_m)$
-- statement:
--   Let $\mathcal N_m$ ($m$ in a finite set $M$) be quantum operations from $\mathbb C^c$ to $\mathbb C^o$ with $\sum_m\mathcal N_m$ trace-preserving, and $\mathcal M(X)=\sum_m\mathcal N_m(X)\otimes|m\rangle\langle m|$ (11.22). Then $\mathcal M$ is trace-preserving and for every density operator $\rho$
--   $$I(\rho,\mathcal M)=\sum_mp_m\,I(\rho,\mathcal N_m),\qquad p_m=\operatorname{tr}\mathcal N_m(\rho),$$
--   a term with $p_m=0$ counting as $0$.
--
--   Differences from the source:
--   - encoding: 'some set of orthogonal states |m>' → the standard basis of C^M; reason: any orthonormal register states give a unitarily equivalent map with the same coherent information
--   - encoding: p_m I(rho, N_m) with p_m = 0 → the product with the zero trace, i.e. 0; reason: (7.3) is undefined there and the paper's sum gives such a term weight 0
--   - generalization: N_m on H_c → N_m from C^c to C^o; reason: the paper's results hold for different input and output spaces (p. 14; the register map itself changes the output space)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eq. (11.28): coherent information of the register map equals the average coherent information (Sec. XI A), p. 22

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. XI A, Eqs. (11.22)–(11.28), p. 22: for quantum operations `N_m` (`m ∈ M`, finite) with
`Σ_m N_m` trace-preserving, the register map `M(X) = Σ_m N_m(X) ⊗ |m⟩⟨m|` is trace-preserving and,
for every density `ρ`, `I(ρ, M) = Σ_m p_m I(ρ, N_m)` with `p_m = tr N_m(ρ)` (a term with `p_m = 0`
counts as `0`). -/
theorem register_map {c o M : Type} [Fintype c] [DecidableEq c] [Fintype o] [DecidableEq o]
    [Fintype M] [DecidableEq M] (N : M → Op c o) (hN : ∀ m, IsQuantumOperation (N m))
    (hsum : IsChannel (∑ m, N m)) (ρ : Matrix c c ℂ) (hρ : IsDensity ρ) :
    IsChannel (registerMap N) ∧
    coherentInfo ρ (registerMap N) = ∑ m, (N m ρ).trace.re * coherentInfo ρ (N m) := by sorry

end BNSNoisyChannel
