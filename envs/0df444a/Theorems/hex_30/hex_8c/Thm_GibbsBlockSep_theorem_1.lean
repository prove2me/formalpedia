-- Prove2me | Theorems.hex_30.hex_8c.Thm_GibbsBlockSep_theorem_1
-- name    : GibbsBlockSep.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:30.227986+00:00
-- url     : https://prove2.me/theorems/308cba90-6c59-5144-916d-efb415911a80
-- title:
--   Theorem 1 — block separability of the 1D Gibbs state at any temperature: an exact mixture of products of MPSs on contiguous blocks of at most $C_\beta$ qubits, bond dimension $\le C_\beta$
-- statement:
--   Let $H=\sum_{j=1}^Nh_j$ be a geometrically local Hamiltonian on a ring of $N$ qubits:
--   * each local term $h_j$ acts on the $r\ge2$ adjacent qubits $[j,j+r-1]$ (modulo $N$);
--   * $\|h_j\|_\infty\le1$.
--
--   Let $0\le\beta<\infty$ and $C_\beta=\exp(\exp(c_r\tilde\beta))$, where $\tilde\beta=\max(1,\beta)$ and $c_r=e^{16r}$. Then:
--
--   **(i)** The Gibbs state is exactly a mixture of product states
--   $$g_\beta=\sum_\mu p_\mu\bigotimes_{s=1}^{q}|\psi^{(\mu)}_s\rangle\langle\psi^{(\mu)}_s|_{A^{(\mu)}_s}.$$
--   This is a finite convex combination over partitions of the ring into contiguous blocks $A^{(\mu)}_1,\dots,A^{(\mu)}_q$, a block possibly wrapping from site $N$ to site $1$, and each $\psi^{(\mu)}_s$ is a unit vector on the qubits of its block.
--
--   **(ii)** Every block contains at most $C_\beta$ qubits.
--
--   **(iii)** Every tensor factor $|\psi^{(\mu)}_s\rangle$, read in its block's cyclic order, is a matrix product state of bond dimension $\chi\le C_\beta$.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - encoding: a mixture Σ_µ p_µ over partitions of the ring into contiguous blocks → a finite family indexed by Fin K with p_µ ≥ 0, Σ p_µ = 1; each partition a CycPartition (start label and length of every block, the block-site map a bijection onto the ring); reason: Lean convention; the same mixtures
--   - reading: |ψ_s⟩ "is a matrix product state (MPS) of bond dimension χ ≤ C_β" → ∃ χ ∈ ℕ with χ ≤ C_β and IsQubitMPS χ ψ_s: an open-boundary MPS of bond dimension at most χ (zero padding) in the block's cyclic order starting at its first site; reason: a state on a block of the ring is an MPS along the block; the paper's construction gives an open-boundary MPS along each block
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Theorem 1, p. 2

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_68.hex_04.Def_ThermalMPSChain_Entanglement
import Definitions.hex_cc.hex_09.Def_QuantumFunctionalEstimation_Master_Supplement_Testing
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
import Definitions.hex_62.hex_a0.Def_GibbsBlockSep_BlockMixture

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Theorem 1 (arXiv:2609.35973v1, p. 2), block separability of the Gibbs state at any temperature in 1D.
For every geometrically `r`-local ring Hamiltonian and every `0 ≤ β < ∞`, the Gibbs state is exactly a
mixture `g_β = ∑_μ p_μ ⨂_{s=1}^q |ψ^{(μ)}_s⟩⟨ψ^{(μ)}_s|_{A^{(μ)}_s}` over partitions of the ring into
contiguous blocks `A^{(μ)}_s` of at most `C_β = exp(exp(c_r β̃))` qubits, `c_r = exp(16r)`,
`β̃ = max(1, β)`, each `|ψ^{(μ)}_s⟩` an MPS of bond dimension `χ ≤ C_β`.
Clauses: (i) the decomposition; (ii) block sizes; (iii) bond dimensions. -/
theorem theorem_1 (N r : ℕ) [NeZero N] (H : RingHam N r) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (K : ℕ) (p : Fin K → ℝ) (P : Fin K → CycPartition N)
      (ψ : (μ : Fin K) → (s : Fin (P μ).q) →
        QuantumFunctionalEstimation.Master.Supplement.UnitVector (Config ((P μ).len s))),
      (∀ μ, 0 ≤ p μ) ∧ ∑ μ, p μ = 1 ∧
      -- (i) the exact decomposition (2)
      H.gibbs β = ∑ μ, ((p μ : ℝ) : ℂ) • pureBlockProduct (P μ) (ψ μ) ∧
      -- (ii) every block has at most C_β qubits
      (∀ μ s, (((P μ).len s : ℕ) : ℝ) ≤ Cbeta r β) ∧
      -- (iii) every block factor is an MPS of bond dimension χ ≤ C_β
      (∀ μ s, ∃ χ : ℕ, (χ : ℝ) ≤ Cbeta r β ∧ IsQubitMPS χ (ψ μ s)) := by sorry

end GibbsBlockSep
