-- Prove2me | Theorems.hex_1d.hex_fc.Thm_MadhokDiscord_eq_kw
-- name    : MadhokDiscord.eq_kw
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:44.785071+00:00
-- url     : https://prove2.me/theorems/1dfcc417-e829-5121-9672-75b88d701d78
-- title:
--   Display after Eq. (4) — $\overline{\mathcal D}(\rho_{AC})=E_C(\rho_{AB})+S(\rho_C)-S(\rho_{AC})$ for pure $\rho_{ABC}$
-- statement:
--   For every pure state $\rho_{ABC}=|\psi\rangle\langle\psi|$ on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$: the limits $E_C(\rho_{AB})=\lim_nE_F(\rho_{AB}^{\otimes n})/n$ and $\overline{\mathcal D}(\rho_{AC})=\lim_n\mathcal D(\rho_{AC}^{\otimes n})/n$ exist, where the discord of $\rho_{AC}$ is measured on $C$, and
--   $$\overline{\mathcal D}(\rho_{AC})=E_C(\rho_{AB})+S(\rho_C)-S(\rho_{AC}).$$
--
--   Differences from the source:
--   - reading: D̄(ρ_AC) = E_C(ρ_AB) + S(ρ_C) − S(ρ_AC), with E_C 'the regularized version of the entanglement of formation' → ∃ e, E_F(ρ_AB^{⊗n})/n → e and D(ρ_AC^{⊗n})/n → e + S(ρ_C) − S(ρ_AC); entCost ρ_AB = e and discordReg ρ_AC = entCost ρ_AB + S(ρ_C) − S(ρ_AC); reason: the paper defines both sides as limits; their existence is asserted so the identity is not about limUnder junk values
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Display after Eq., p. 2

import Definitions.hex_56.hex_b9.Def_MadhokDiscord_Ancilla
import Definitions.hex_77.hex_eb.Def_MadhokDiscord_Entanglement

open Filter Topology

namespace MadhokDiscord

/-- **Display after Eq. (4)** (Madhok, Datta, arXiv:1008.4135v2, p. 2): for a pure state
`ρ_ABC = |ψ⟩⟨ψ|`, `D̄(ρ_AC) = E_C(ρ_AB) + S(ρ_C) − S(ρ_AC)`, where `D̄(ρ_AC)` is the regularized
discord of `ρ_AC` measured on `C` and `E_C(ρ_AB) = lim_n E_F(ρ_AB^{⊗n})/n` is the regularized
entanglement of formation; both limits exist. -/
theorem eq_kw {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ψ : EuclideanSpace ℂ (A × (B × C))) (hψ : ‖ψ‖ = 1) :
    ∃ e : ℝ,
      Tendsto (fun n : ℕ => EoF (tensorPow (traceOutLast (QAlgorithms.pureDensity ψ)) n) / n)
        atTop (𝓝 e) ∧
      Tendsto (fun n : ℕ => discord (tensorPow (traceOutMiddle (QAlgorithms.pureDensity ψ)) n) / n)
        atTop (𝓝 (e +
          QAlgorithms.vnEntropy (QAlgorithms.traceLeft (traceOutMiddle (QAlgorithms.pureDensity ψ))) -
          QAlgorithms.vnEntropy (traceOutMiddle (QAlgorithms.pureDensity ψ)))) ∧
      entCost (traceOutLast (QAlgorithms.pureDensity ψ)) = e ∧
      discordReg (traceOutMiddle (QAlgorithms.pureDensity ψ)) =
        entCost (traceOutLast (QAlgorithms.pureDensity ψ)) +
          QAlgorithms.vnEntropy (QAlgorithms.traceLeft (traceOutMiddle (QAlgorithms.pureDensity ψ))) -
          QAlgorithms.vnEntropy (traceOutMiddle (QAlgorithms.pureDensity ψ)) := by sorry

end MadhokDiscord
