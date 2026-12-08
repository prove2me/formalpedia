-- Prove2me | Theorems.hex_3d.hex_01.Thm_ChoiAlmostIID_theorem_2
-- name    : ChoiAlmostIID.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:00.772203+00:00
-- url     : https://prove2.me/theorems/3d017a8c-7fb2-58e5-9ed3-5009403e0b1c
-- title:
--   Theorem 2 (universal robustness of quantum communication), Eq. (147) — $Q_{\mathrm{univ}}(\mathfrak S_\Phi)=\inf_{\mathbf N\in\mathfrak S_\Phi}Q(\mathbf N)=Q(\Phi)$
-- statement:
--   Let $\Phi\in\mathrm{CPTP}(A,B)$ be a channel between finite-dimensional systems. Then
--   $$Q_{\mathrm{univ}}(\mathfrak S_\Phi)=\inf_{\mathbf N\in\mathfrak S_\Phi}Q(\mathbf N)=Q(\Phi).$$
--   Here $\mathfrak S_\Phi$ is the class of channel sequences $\mathbf N=\{\mathcal N^{(n)}\}$ for which one sequence $r_n\in\{0,\dots,n\}$ with $r_n/n\to0$ makes every $\mathcal N^{(n)}$ an $(n\ r_n)$-Choi-almost-iid channel along $\Phi$ (Definition 2). A quantum code at blocklength $n$ is an encoding channel $\mathcal E^{(n)}\in\mathrm{CPTP}(M_n,A^n)$ and a decoding channel $\mathcal D^{(n)}\in\mathrm{CPTP}(B^n,M_n)$ with transmission error $\varepsilon_\diamond=\tfrac12\|\mathcal D^{(n)}\circ\mathcal N^{(n)}\circ\mathcal E^{(n)}-\mathrm{id}_{M_n}\|_\diamond$; $R\ge0$ is achievable for $\mathbf N$ if some codes have $\varepsilon_\diamond\to0$ and $\liminf\frac1n\log_2|M_n|\ge R$, and $Q(\mathbf N)$ is the supremum of achievable rates (Definition 5). $Q(\Phi)$ is $Q$ of the memoryless sequence $\{\Phi^{\otimes n}\}$. $R$ is universally achievable if ONE code sequence with $\liminf\frac1n\log_2|M_n|\ge R$ has $\varepsilon_\diamond\to0$ for every $\mathbf N\in\mathfrak S_\Phi$, and $Q_{\mathrm{univ}}(\mathfrak S_\Phi)$ is the supremum of these rates (Definition 6). The statement has two conjuncts: $Q_{\mathrm{univ}}=\inf Q$ and $\inf Q=Q(\Phi)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: capacities as suprema of achievable rates (real numbers) → suprema in [0, infinity] (ENNReal.ofReal of the achievable rates R >= 0); reason: the paper never proves the set of achievable rates bounded; a real sSup would return the junk value 0 on an unbounded set
--   - encoding: liminf_n (1/n) log M_n >= R → for every delta > 0, eventually (1/n) log_2 M_n >= R - delta; reason: equivalent for every real sequence (liminf in the extended reals); avoids the junk liminf of an unbounded real sequence
--   - encoding: message set / message system of size M_n, |M_n| → a finite nonempty type (M_n >= 1); reason: a code has at least one message; excludes only the empty code, for which log 0 is undefined
--   - encoding: for every n, N^(n) is (n r_n)-Choi-almost-iid along Phi (class S_Phi, p. 16) → for every n >= 1, and every N^(n) (including n = 0) a channel; reason: Definition 2 is stated for n >= 1; a single blocklength does not affect any limit
--   - encoding: diamond norm in eps_diamond = (1/2)||D o N o E - id||_diamond (standard, not defined in the paper) → sup over all reference dimensions n and density operators on R_n M of the trace norm of (id tensor Psi)(rho); reason: equals the stabilized norm with a reference of the input dimension; agrees with the published WildeQIT.diamondNorm on differences of channels
-- source:
--   arXiv:2610.00442v1, Theorem 2, p. 27

import Mathlib
import Definitions.hex_24.hex_ec.Def_ChoiAlmostIID_Capacity

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Theorem 2, Eq. (147), p. 27 (universal robustness of quantum communication): for every
`Φ ∈ CPTP(A, B)`, `Q_univ(𝔖_Φ) = inf_{N ∈ 𝔖_Φ} Q(N) = Q(Φ)`, where `Q(Φ) = Q({Φ^{⊗n}})` is the
operational quantum capacity of the memoryless sequence (Definition 5). -/
theorem theorem_2 {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) :
    capQUniv Φ = ⨅ N ∈ choiClass Φ, capQ N ∧
    ⨅ N ∈ choiClass Φ, capQ N = capQ (memoryless Φ) := by sorry

end ChoiAlmostIID
