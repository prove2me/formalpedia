-- Prove2me | Theorems.hex_18.hex_8f.Thm_ChainMapGadgets_proposition_6_1
-- name    : ChainMapGadgets.proposition_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:20.397309+00:00
-- url     : https://prove2.me/theorems/188f8707-6d90-527a-8b42-928defa43476
-- title:
--   Proposition 6.1 — the minimum schedule depth of $U_{\gamma_1}$ equals the maximum degree $\Delta(\gamma_1)$
-- statement:
--   For every $\gamma_1\in\mathbb F_2^{n_A\times n_B}$, the minimum number of time steps of a schedule of the CNOT gates of $U_{\gamma_1}$ (a partition of the edge set $E_{\gamma_1}$ of the bipartite interaction graph $G_{\gamma_1}$ into matchings, two gates being parallel iff they share no qubit) equals $\Delta(\gamma_1)=\max\{\Delta_A(\gamma_1),\Delta_B(\gamma_1)\}$, the largest number of ones in a row or column of $\gamma_1$ (Eqs. (50)-(52)). This is König's line colouring theorem for $G_{\gamma_1}$.
--
--   Differences from the source:
--   - reading: "the minimum circuit depth required to realise the unitary $U_{\gamma_1}$" → the least number of matchings in a partition of $E_{\gamma_1}$ (a schedule of the gates of $U_{\gamma_1}$); reason: the paragraph before the proposition defines a valid schedule implementing $U_{\gamma_1}$ this way (p. 12); over arbitrary circuits the claim is false: a single control with $\Delta$ targets is a fanout realisable with intra-block CNOTs in depth $O(\log\Delta)$
--   - generalization: $\gamma_1$ a feasible coupling ($\gamma_1\in\mathrm{Hom}_1(B,A)$) → every $\gamma_1\in\mathbb F_2^{n_A\times n_B}$; reason: feasibility is not used; the statement specializes to feasible couplings
--   - encoding: $\sum_j(\gamma_1)_{ij}$, $\sum_i(\gamma_1)_{ij}$ → the number of ones in row $i$, column $j$ (sums in $\mathbb N$); a maximum over an empty index set is $0$; reason: the sums count edges, not $\mathbb F_2$ sums
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Proposition 6.1, p. 12

import Mathlib
import Definitions.hex_a3.hex_56.Def_ChainMapGadgets_Coupling

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Proposition 6.1** (arXiv:2607.02482v1, Proposition 6.1, p. 12). Let
`γ₁ ∈ 𝔽₂^{n_A × n_B}` be a feasible coupling and `G_γ₁` its bipartite interaction graph (50).
Then the minimum circuit depth required to realise the unitary `U_γ₁` is
`Δ(γ₁) = max{Δ_A(γ₁), Δ_B(γ₁)}` (51)-(52).

Reading (p. 12): a schedule implementing `U_γ₁` is a partition of the edge set `E_γ₁` (the gates
`CNOT_{a_i → b_j}` with `(γ₁)_{ij} = 1`) into matchings, one per time step; the minimum depth
`minDepth γ₁` is the least number of time steps of such a schedule (König's line colouring theorem
for `G_γ₁`). Stated for every `γ₁` (feasibility is not used). Degrees are row and column sums in
`ℕ`. -/
theorem proposition_6_1 {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) :
    minDepth γ1 = maxDegree γ1 := by sorry

end ChainMapGadgets
