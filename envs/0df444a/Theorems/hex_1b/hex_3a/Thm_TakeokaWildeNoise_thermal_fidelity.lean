-- Prove2me | Theorems.hex_1b.hex_3a.Thm_TakeokaWildeNoise_thermal_fidelity
-- name    : TakeokaWildeNoise.thermal_fidelity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:34.364493+00:00
-- url     : https://prove2.me/theorems/1b3a7e83-037f-53be-b676-665800a130e1
-- title:
--   Thermal-state fidelity, Eqs. (34)-(35)
-- statement:
--   For $N_1,N_2\ge0$,
--   $$F(\theta(N_1),\theta(N_2))=\Big(\sqrt{(N_1+1)(N_2+1)}-\sqrt{N_1N_2}\Big)^{-2},$$
--   where $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2$.
--
--   Differences from the source:
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: F(ρ, σ) ≡ ‖√ρ√σ‖₁² → fidelity ρ σ = (Tr √(√ρ σ √ρ))², the square roots and the trace from complete eigenbases; reason: ‖√ρ√σ‖₁ = Tr|√ρ√σ| = Tr √(√ρσ√ρ); the same value
--   - reading: (34) = F(θ(N^1_B), θ(N^2_B)) + O(1/N_S) with the closed form in (34) → the exact identity F(θ(N₁), θ(N₂)) = (√((N₁+1)(N₂+1)) − √(N₁N₂))⁻²; reason: the right sides of (34) and (35) agree up to O(1/N_S) and do not depend on N_S, so they are equal
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Thermal-state fidelity, Eqs. (34)-(35), p. 5

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

namespace TakeokaWildeNoise

/-- Thermal-state fidelity, implicit in Eqs. (34)-(35) (arXiv:1611.09165v1, p. 5): for
`N₁, N₂ ≥ 0`, `F(θ(N₁), θ(N₂)) = (√((N₁+1)(N₂+1)) − √(N₁N₂))⁻²`, with `F(ρ, σ) = ‖√ρ√σ‖₁²`. -/
theorem thermal_fidelity (N₁ N₂ : ℝ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    fidelity (thermal N₁) (thermal N₂) =
      ((Real.sqrt ((N₁ + 1) * (N₂ + 1)) - Real.sqrt (N₁ * N₂)) ^ 2)⁻¹ := by sorry

end TakeokaWildeNoise
