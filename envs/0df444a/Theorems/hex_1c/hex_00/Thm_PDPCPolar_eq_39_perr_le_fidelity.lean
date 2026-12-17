-- Prove2me | Theorems.hex_1c.hex_00.Thm_PDPCPolar_eq_39_perr_le_fidelity
-- name    : PDPCPolar.eq_39_perr_le_fidelity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:37.826303+00:00
-- url     : https://prove2.me/theorems/1c005e86-f0dc-56d8-807d-dfc078379219
-- title:
--   Eq. (39): $P_{\rm err}(W)\le(d-1)F(W)$ (for every CQ channel)
-- statement:
--   Let $d$ be prime and $W:u\mapsto\rho_u$ ($u\in\mathbb F_d$) a CQ channel with density matrices $\rho_u$ on a finite-dimensional output and an input distribution $\pi$. Then
--   $$P_{\rm err}(W)\le(d-1)F(W).$$
--   In particular this holds in both cases of the paper: for classical channels ($\rho_u=\sum_yP(y|u)|y\rangle\langle y|$ commuting, any $\pi$) and for heralded mixtures of symmetric $d$-ary PSCs with uniform $\pi$.
--
--   Differences from the source:
--   - generalization: two cases: CQ channels with commuting outputs and any π, and heralded mixtures of symmetric d-ary PSCs with uniform π → every CQ channel with any input distribution; reason: the Barnum–Knill pretty-good-measurement bound (platform QAlgorithms.Papers.BarnumKnill02.pgm_success_ge_one_sub_sum_bures, root fidelity) gives P_err ≤ Σ_{u≠u′} √(π(u)π(u′)) F(ρ_u, ρ_{u′}) = (d−1)F(W) for every CQ channel; both of the paper's cases are instances
--   - encoding: CQ channel u ↦ ρ_u with input distribution π → its branches π(u) ρ_u (cqBranches); reason: F(W) and P_err(W) are functions of the branches; same values
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Eq. (39) P_err(W) ≤ (d−1) F(W), p. 10

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_dc.hex_19.Def_PDPCPolar_CQ

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Eq. (39), p. 10 (stated for every CQ channel).
For every CQ channel `W : u ↦ ρ_u` (`u ∈ F_d`, `ρ_u` density matrices on a finite-dimensional
output `Y`) and every input distribution `π`, `P_err(W) ≤ (d − 1) F(W)`. The paper states it for
the two cases it uses: classical channels (commuting outputs `ρ_u = ∑_y P(y|u)|y⟩⟨y|`, any `π`) and
heralded mixtures of symmetric `d`-ary PSCs with uniform `π`; both are instances. -/
theorem eq_39_perr_le_fidelity (d : ℕ) [Fact d.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    (π : ZMod d → ℝ) (hπ : IsProbVec π) (ρ : ZMod d → Matrix Y Y ℂ)
    (hρ : ∀ u, ZeroCapacityChannels.IsDensity (ρ u)) :
    perr (cqBranches π ρ) ≤ ((d : ℝ) - 1) * pairFid (cqBranches π ρ) := by sorry

end PDPCPolar
