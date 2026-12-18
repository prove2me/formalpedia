-- Prove2me | Theorems.hex_08.hex_7c.Thm_PDPCPolar_lemma_2
-- name    : PDPCPolar.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:52.261226+00:00
-- url     : https://prove2.me/theorems/087c0aff-1fcd-5901-8184-c157827e8c2b
-- title:
--   Lemma 2 (coherent information decomposition): $-H(A|B)_\sigma=\log_2d-H(A|B)_\rho-H(X|AB)_\tau$
-- statement:
--   Let $d$ be prime and $\sigma_{AB}$ an arbitrary state on $\mathbb C^d\otimes\mathcal H_B$ ($\mathcal H_B$ finite-dimensional). Define $\rho_{AB}=\sum_{k\in\mathbb F_d}|k\rangle\langle k|_A\sigma_{AB}|k\rangle\langle k|_A$ and $\tau_{XAB}=\frac1d\sum_{x\in\mathbb F_d}|x\rangle\langle x|_X\otimes Z^x_A\sigma_{AB}Z^{-x}_A$. Then
--   $$-H(A|B)_\sigma=\log_2d-H(A|B)_\rho-H(X|AB)_\tau,$$
--   with entropies in bits.
--
--   Differences from the source:
--   - reading: systems B, E (and the ensemble's B, E) of unstated dimension → finite-dimensional systems, given by finite index types with vectors as functions to ℂ and operators as matrices; reason: the paper never states the dimension of B or E, but Secs. 2.1–3 work with finite-dimensional systems throughout (qudits ℂ^d, traces, POVMs, entropies), every application is a PDPC with B, E ≅ ℂ^d, and the bosonic modes of Sec. 2.5 enter only through Lemma 3 after truncation to Fock levels < d
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Lemma 2, p. 5

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Lemma 2 (coherent information decomposition), p. 5.
For an arbitrary state `σ_AB` (`A = ℂ^d`, `d` prime, `B` finite-dimensional), with
`ρ_AB = ∑_{k ∈ F_d} |k⟩⟨k|_A σ_AB |k⟩⟨k|_A` and
`τ_XAB = (1/d) ∑_{x ∈ F_d} |x⟩⟨x|_X ⊗ Z^x_A σ_AB Z^{−x}_A`,
`−H(A|B)_σ = log₂ d − H(A|B)_ρ − H(X|AB)_τ` (6). -/
theorem lemma_2 (d : ℕ) [Fact d.Prime] {β : Type} [Fintype β] [DecidableEq β]
    (σ : Matrix (ZMod d × β) (ZMod d × β) ℂ) (hσ : ZeroCapacityChannels.IsDensity σ) :
    let ρ : Matrix (ZMod d × β) (ZMod d × β) ℂ := fun ab ab' => if ab.1 = ab'.1 then σ ab ab' else 0
    let τ : Matrix (ZMod d × (ZMod d × β)) (ZMod d × (ZMod d × β)) ℂ := fun xab xab' =>
      if xab.1 = xab'.1 then ((1 / (d : ℝ) : ℝ) : ℂ) * zConjA xab.1 σ xab.2 xab'.2 else 0
    negCondEnt σ = Real.logb 2 d - condEnt ρ - condEnt τ := by sorry

end PDPCPolar
