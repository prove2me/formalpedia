-- Prove2me | Theorems.hex_0a.hex_ad.Thm_ProductStateApprox_corollary_7
-- name    : ProductStateApprox.corollary_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:47.450288+00:00
-- url     : https://prove2.me/theorems/0aad3557-b9ee-5ac5-9fdb-8750065d35d7
-- title:
--   Corollary 7 (energy bound (9)) — a block-product state with $\operatorname{tr}(H\phi)\le e_0(H)+9(d^2\bar\Phi_G\mathbb E_iS(V_i)/(Dm))^{1/6}+\frac1m+\frac mn$
-- statement:
--   Let $G$ be a $D$-regular graph on $n$ qudits of dimension $d$, $m$ a positive integer dividing $n$, $V_1,\dots,V_{n/m}$ a partition into blocks of size $m$, and $H=\frac2{nD}\sum_{(i,j)\in E}H_{i,j}$ as in Corollary 4. For every ground state $\psi_0$ of $H$ ($\langle\psi_0|H|\psi_0\rangle=e_0(H)$) there is $|\phi\rangle=|\phi_1\rangle^{V_1}\otimes\dots\otimes|\phi_{n/m}\rangle^{V_{n/m}}$ with
--   $$\operatorname{tr}(H\phi)\le e_0(H)+9\Big(\frac{d^2\bar\Phi_G}{D}\cdot\frac{\mathbb E_iS(V_i)_{\psi_0}}{m}\Big)^{1/6}+\frac1m+\frac mn,$$
--   $\bar\Phi_G=\mathbb E_i\Phi_G(V_i)$ and $S(V_i)_{\psi_0}$ the entanglement entropy (nats) of the block.
--
--   Differences from the source:
--   - reading: 'D-regular graph' → a simple graph on Fin n, every vertex of degree D, with 0 < D; reason: the bound divides by D and the edge average needs an edge; graphs in the paper are simple undirected constraint graphs
--   - reading: H_{i,j} with ‖H_{i,j}‖ ≤ 1 acting on qudits i, j → H_{i,j} Hermitian with operator norm ‖H_{i,j}‖ ≤ 1, embedded as H_{i,j} ⊗ I; reason: Hamiltonian terms are Hermitian (Eq. (1), Section 1.2)
--   - encoding: one term H_{i,j} per edge (i, j) ∈ E → a family h i j used for the edges {i, j} with i < j (the other entries are not used); reason: one term per unordered edge
--   - reading: the last sentence 'There is a classical string of length O(n2^m log(1/δ)) describing |ϕ⟩ to accuracy δ.' → not part of the Lean statement (the milestone is the energy bound (9)); reason: the O-constant is not given, accuracy names no metric, the paper gives no proof, and with an absolute constant the length cannot hold for d ≥ 3 (n/m unit vectors of ℂ^{d^m}); recorded as inventory atom cor-7.description (V2/V3), not planned
--   - encoding: n = |V| vertices (an average over a nonempty edge set) → n = 0 is admitted (the empty graph is D-regular), where the edge average is 0/0 = 0 and m/n = 0; reason: the inequality is then trivially true; no instance of the source is changed
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Corollary 7, p. 7

import Mathlib
import Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Corollary 7, Eq. (9), p. 7: with `G` (`D`-regular) and the blocks `V_b = B⁻¹(b)` of size `m`
as in Theorem 6 and `H = (2/(nD)) Σ_{(i,j)∈E} H_{i,j}` as in Corollary 4, for every ground state
`ψ_0` of `H` (`⟨ψ_0|H|ψ_0⟩ = e0(H)`) there is a block-product state
`|ϕ⟩ = |ϕ_1⟩^{V_1} ⊗ ⋯ ⊗ |ϕ_{n/m}⟩^{V_{n/m}}` with
`tr(Hϕ) ≤ e0(H) + 9 (d² Φ̄_G/D · E_b S(V_b)_{ψ_0}/m)^{1/6} + 1/m + m/n`. -/
theorem corollary_7 {n d D m : ℕ} (hd : 0 < d) (hD : 0 < D) (hm : 0 < m) (hmn : m ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree D)
    (B : Fin n → Fin (n / m)) (hB : IsBlockPartition B m)
    (h : ∀ i j : Fin n, Matrix ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d)
      ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d) ℂ)
    (hh : ∀ i j, G.Adj i j → i < j → IsTwoLocalTerm (h i j))
    (ψ₀ : (Fin n → Fin d) → ℂ) (hψ₀ : IsUnitVec ψ₀)
    (hgs : energy (regularHamiltonian G D h) ψ₀ = groundEnergy (regularHamiltonian G D h)) :
    ∃ φ : ∀ b : Fin (n / m), ({a // B a = b} → Fin d) → ℂ, (∀ b, IsUnitVec (φ b)) ∧
      energy (regularHamiltonian G D h) (blockVec B φ) ≤
        groundEnergy (regularHamiltonian G D h) +
          9 * ((d : ℝ) ^ 2 * avgBlockExpansion G B / D * (avgBlockEntropy B ψ₀ / m)) ^
            ((1 : ℝ) / 6) + 1 / (m : ℝ) + (m : ℝ) / n := by sorry

end ProductStateApprox
