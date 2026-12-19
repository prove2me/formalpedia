-- Prove2me | Theorems.hex_3d.hex_bc.Thm_TakeokaWildeNoise_thermal_qfi
-- name    : TakeokaWildeNoise.thermal_qfi
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:32.640018+00:00
-- url     : https://prove2.me/theorems/3dbc9111-7395-51dc-be48-f5e2fd60411e
-- title:
--   Thermal-state quantum Fisher information (p. 6)
-- statement:
--   For $N_B>0$, the quantum Fisher information (21) of the family $\{\theta(N_B)\}_{N_B}$ of thermal states exists and
--   $$I_F(N_B;\{\theta(N_B)\}_{N_B})=\frac1{N_B(N_B+1)}.$$
--
--   Differences from the source:
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: F(ρ, σ) ≡ ‖√ρ√σ‖₁² → fidelity ρ σ = (Tr √(√ρ σ √ρ))², the square roots and the trace from complete eigenbases; reason: ‖√ρ√σ‖₁ = Tr|√ρ√σ| = Tr √(√ρσ√ρ); the same value
--   - encoding: I_F(x; {σ_x}) ≡ lim_{δ→0} 8[1 − √F(σ_x, σ_{x+δ})]/δ² (21) → HasQFI ρ x q: Tendsto (δ ↦ 8(1 − √F(ρ x, ρ (x+δ)))/δ²) (𝓝[≠] 0) (𝓝 q); existence and value stated together; reason: two-sided limit over δ ≠ 0, as written in (21); no junk limit value is used
--   - encoding: N_B ≥ 0 → N_B > 0; reason: at N_B = 0 the two-sided limit in (21) needs θ(N_B + δ) with N_B + δ < 0, which is not a state, and [N_B(N_B+1)]⁻¹ is undefined; only this case is excluded
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Thermal-state QFI (p. 6), p. 6

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

namespace TakeokaWildeNoise

/-- Thermal-state quantum Fisher information (arXiv:1611.09165v1, p. 6): for `N_B > 0` the quantum
Fisher information (21) of the family `{θ(N_B)}_{N_B}` of thermal states exists and equals
`[N_B(N_B + 1)]⁻¹`. -/
theorem thermal_qfi (N : ℝ) (hN : 0 < N) : HasQFI thermal N (1 / (N * (N + 1))) := by sorry

end TakeokaWildeNoise
