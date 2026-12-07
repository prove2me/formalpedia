-- Prove2me | Theorems.hex_30.hex_a5.Thm_BulkSpectralGap_main_result_kagome_S144
-- name    : BulkSpectralGap.main_result_kagome_S144
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:18.578479+00:00
-- url     : https://prove2.me/theorems/30a5f535-0c2a-5cdf-8e1e-9f36d09ccb6b
-- title:
--   Kagome bound (S144) — $\Delta_{\mathrm{bulk}}\le0.94J$ for the kagome Heisenberg antiferromagnet
-- statement:
--   For every $J>0$, the spin-$\tfrac12$ kagome lattice Heisenberg antiferromagnet of Eq. (S131) satisfies
--   $$\Delta_{\mathrm{bulk}}\le0.94\,J,\tag{S144}$$
--   and no KMS ground state of the KLHM has a locally non-degenerate bulk spectral gap larger than $0.94J$.
--
--   The bound comes from the level $(L,d)=(4,3)$ of the hierarchy and improves the analytical bound $4J/3$ of Remark 4.1.
--
--   Differences from the source:
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
--   - encoding: $\Delta_{\mathrm{bulk}}=\sup\{\gamma\ge0\mid G_\gamma\ne\emptyset\}$ as a number → a value in $[0,\infty]$; reason: Lean convention; the supremum of an unbounded set is $\infty$ instead of a junk value
--   - reading: “no KMS ground state … can have a locally non-degenerate bulk spectral gap larger than $0.94J$” → for every KMS ground state and every $\gamma>0.94J$, the gap condition of Definition 1.7 with parameter $\gamma$ fails; reason: a gap “larger than $0.94J$” means Definition 1.7 holds with some $\gamma>0.94J$
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Section 4.2, Eq. (S144), p. 43 (Table S2; Remarks 4.1, 4.2)

import Mathlib
import Definitions.hex_ff.hex_47.Def_BulkSpectralGap_Lattices
import Definitions.hex_eb.hex_79.Def_BulkSpectralGap_BulkHamiltonian

namespace BulkSpectralGap

/-- **Main result for the kagome lattice Heisenberg antiferromagnet** (arXiv:2606.03836v5,
Eq. (S144), p. 43). For every coupling `J > 0`, the spin-1/2 KLHM on the kagome lattice satisfies
`Δ_bulk ≤ 0.94 J`; no KMS ground state of the KLHM has a locally non-degenerate bulk spectral gap
larger than `0.94 J`. -/
theorem main_result_kagome_S144 (J : ℝ) (hJ : 0 < J) :
    (klhm J).bulkGap ≤ ENNReal.ofReal (0.94 * J) ∧
      ∀ ω, (klhm J).IsKMSGroundState ω → ∀ γ : ℝ, 0.94 * J < γ → ¬ HasLocNondegGap (klhm J) ω γ := by sorry

end BulkSpectralGap
