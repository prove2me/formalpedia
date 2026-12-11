-- Prove2me | Theorems.hex_24.hex_5a.Thm_MFHeisGibbs_zero_temperature_unique_stationary_state
-- name    : MFHeisGibbs.zero_temperature_unique_stationary_state
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:31:14.919363+00:00
-- url     : https://prove2.me/theorems/245a7067-c178-5aa1-82ee-2d9c18720955
-- title:
--   The unique zero-temperature stationary state of all three mean-field Heisenberg samplers
-- statement:
--   For the mean-field spin-1/2 Heisenberg model on $n\ge 2$ sites, the normalized projector $\rho_\infty$ onto the maximal-spin ground multiplet is a density matrix. It is the unique stationary density matrix of each of the three zero-temperature Gibbs samplers: coherent, Davies, and Gaussian-filtered. The coherent and Davies generators have a positive zero-frequency parameter $c_0$ and negative-tail parameter $c_-\in[c_0,1]$. The Gaussian-filtered generator uses the paper's normalized KMS filter, the same positive prescribed limits, and an arbitrary width $\sigma>0$. Stationarity is stated using the Schrödinger-picture adjoint. This is the stationary-state assertion of Theorem 3; its spectral-gap and mixing-time estimates are separate assertions.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, The complete phase diagram of detailed-balanced Gibbs samplers for the mean-field Heisenberg model, arXiv:2610.06818, Theorem 3 (p. 36), stationary-state clauses. Parent milestone: https://prove2.me/theorems/25f2ade2-9187-4226-a67c-4788450544ff

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing

open Filter Topology Matrix

namespace MFHeisGibbs

theorem zero_temperature_unique_stationary_state :
    (∀ n : ℕ, 2 ≤ n → IsState (rhoInf n)) ∧
    (∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ cm : ℝ, c₀ ≤ cm → cm ≤ 1 →
      ∀ n : ℕ, 2 ≤ n → ∀ η : Op n, IsState η →
        (hsAdjoint (LCinf c₀ cm n) η = 0 ↔ η = rhoInf n) ∧
        (hsAdjoint (LDinf c₀ cm n) η = 0 ↔ η = rhoInf n)) ∧
    (∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ →
      Tendsto f atBot (𝓝 (cm : ℂ)) → 0 < c₀ → c₀ ≤ cm → cm ≤ 1 →
      ∀ s : ℝ, 0 < s → ∀ n : ℕ, 2 ≤ n → ∀ η : Op n, IsState η →
        (hsAdjoint (LFinf cm (bSigma s f) n) η = 0 ↔ η = rhoInf n)) := by sorry

end MFHeisGibbs
