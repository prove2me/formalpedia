-- Prove2me | Theorems.hex_17.hex_bb.Thm_PDPCPolar_pdpc_commuting_outputs
-- name    : PDPCPolar.pdpc_commuting_outputs
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:13.690515+00:00
-- url     : https://prove2.me/theorems/17bb6ad8-c98a-5dee-9596-8821d5955adc
-- title:
--   PDPC property 1: commuting outputs $[N(|x\rangle\langle x|),N(|x^\prime\rangle\langle x^\prime|)]=0$ and commuting $\rho_B(k)$
-- statement:
--   Let $N$ be a PDPC channel with Stinespring isometry (7), $\sum_y|\alpha_{x,y}|^2=1$. Then inputs diagonal in the standard basis lead to commuting outputs: $[N(|x\rangle\langle x|),N(|x'\rangle\langle x'|)]=0$ for all $x,x'\in\mathbb F_d$. Equivalently, for every probability vector $p$, with $|\sigma\rangle_{ABE}=U_{BE}|\chi\rangle_{AB}|0\rangle_E$ and $|\chi\rangle_{AB}=\sum_k\sqrt{p_k}|k\rangle_A|k\rangle_B$, the operators $\rho_B(k)=\langle k|_A\sigma_{AB}|k\rangle_A$ for different $k\in\mathbb F_d$ commute.
--
--   Differences from the source:
--   - encoding: N[ρ] given by the Stinespring dilation (7) → N(ρ) = Σ_y K_y ρ K_y† with K_y = Σ_x α_{x,y}|x−y⟩⟨x|; reason: Tr_E of U ρ U† written in Kraus form; the same map
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, PDPC property 1: commuting outputs (Sec. 2.4), p. 5

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Sec. 2.4, first property of PDPC channels, p. 5.
For a PDPC channel `N` (7), inputs diagonal in the standard basis lead to commuting outputs:
`[N[|x⟩⟨x|], N[|x′⟩⟨x′|]] = 0` for all `x, x′ ∈ F_d`; equivalently, for
`|σ⟩_ABE = U_BE |χ⟩_AB |0⟩_E` with `|χ⟩_AB = ∑_k √p_k |k⟩_A|k⟩_B`, the operators
`ρ_B(k) = ⟨k|_A σ_AB |k⟩_A` for different `k ∈ F_d` commute. -/
theorem pdpc_commuting_outputs (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) :
    (∀ x x' : ZMod d,
      channel α (pureDens (Pi.single x 1)) * channel α (pureDens (Pi.single x' 1)) =
        channel α (pureDens (Pi.single x' 1)) * channel α (pureDens (Pi.single x 1))) ∧
    ∀ p : ZMod d → ℝ, IsProbVec p → ∀ k k' : ZMod d,
      rhoB (sigmaAB α p) k * rhoB (sigmaAB α p) k' = rhoB (sigmaAB α p) k' * rhoB (sigmaAB α p) k := by sorry

end PDPCPolar
