-- Prove2me | Theorems.hex_11.hex_79.Thm_FermionicQC_eq_29_measurement_gate
-- name    : FermionicQC.eq_29_measurement_gate
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:07.975625+00:00
-- url     : https://prove2.me/theorems/1179a699-5da5-52bc-820b-e643784eabe3
-- title:
--   Sec. 7, Eq. (29) (pp. 12-13) — Eq. (29): the four-Majorana gate from measurements and corrections
-- statement:
--   Let $m\ge3$ and $(c_4+ic_5)|\Psi\rangle=0$ (28). With $\Pi^{(4)}_z=\tfrac12(1+zc_0c_1c_3c_4)$ ($z=\pm1$) and $\Pi^{(2)}_y=\tfrac12(1-yc_2c_4)$ ($y=\pm i$), which satisfy $c_0c_1c_3c_4\Pi^{(4)}_z=z\Pi^{(4)}_z$ and $c_2c_4\Pi^{(2)}_y=y\Pi^{(2)}_y$: $\exp(\tfrac{i\pi}4c_0c_1c_2c_3)|\Psi\rangle=2U_{yz}\Pi^{(2)}_y\Pi^{(4)}_z|\Psi\rangle$ for all four outcomes, with $U_{+i,+1}=\exp(\tfrac\pi4c_2c_5)$, $U_{+i,-1}=i\exp(\tfrac\pi2c_0c_1)\exp(\tfrac\pi2c_2c_3)\exp(\tfrac\pi4c_2c_5)$, $U_{-i,+1}=i\exp(\tfrac\pi2c_0c_1)\exp(\tfrac\pi2c_2c_3)\exp(-\tfrac\pi4c_2c_5)$, $U_{-i,-1}=\exp(-\tfrac\pi4c_2c_5)$; $\|\Pi^{(2)}_y\Pi^{(4)}_z\Psi\|^2=\|\Psi\|^2/4$ (each outcome has probability $1/4$); and the final state again satisfies (28).
--
--   Differences from the source:
--   - reading: 'U_{+i,+1} = exp(π/4 c_2c_5) …, etc.' → the four corrections U_yz read off the four lines of (29); reason: the paper writes 'etc.'
--   - encoding: probability 2^{−2} of each outcome combination → ‖Π_y Π_z Ψ‖² = ‖Ψ‖²/4; reason: the probability of the outcome for a normalized Ψ
--   - encoding: Majorana fermions 0, …, 5 → 3 ≤ m; reason: the operators c_0, …, c_5 exist only for m ≥ 3
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 7, Eq. (29) (pp. 12-13)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 7, Eq. (29) (pp. 12-13).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 7, Eq. (29)** (pp. 12-13). Let Majorana fermions `4, 5` form an ancilla pair, `(c_4 + i c_5)|Ψ⟩ = 0`
(28). With `Π^{(4)}_z = ½(1 + z c_0c_1c_3c_4)` (`z = ±1`, the eigenvalue-`z` projector of `c_0c_1c_3c_4`) and
`Π^{(2)}_y = ½(1 - y c_2c_4)` (`y = ±i`, the eigenvalue-`y` projector of `c_2c_4`), for each of the four outcomes
`exp(iπ/4 c_0c_1c_2c_3)|Ψ⟩ = 2 U_{yz} Π^{(2)}_y Π^{(4)}_z |Ψ⟩` with `U_{+i,+1} = exp(π/4 c_2c_5)`,
`U_{+i,-1} = i exp(π/2 c_0c_1) exp(π/2 c_2c_3) exp(π/4 c_2c_5)`, `U_{-i,+1} = i exp(π/2 c_0c_1) exp(π/2 c_2c_3) exp(-π/4 c_2c_5)`,
`U_{-i,-1} = exp(-π/4 c_2c_5)`; each outcome has probability `1/4`; and the ancilla pair stays intact. -/
theorem eq_29_measurement_gate (m : ℕ) (hm : 3 ≤ m) (Ψ : Qubits m → ℂ)
    (hΨ : (cAt m 4 + Complex.I • cAt m 5) *ᵥ Ψ = 0) :
    let c : ℕ → Op m := cAt m
    let G4 : Op m := NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • (c 0 * c 1 * c 2 * c 3))
    let P4 : ℂ → Op m := fun z => (1 / 2 : ℂ) • (1 + z • (c 0 * c 1 * c 3 * c 4))
    let P2 : ℂ → Op m := fun y => (1 / 2 : ℂ) • (1 - y • (c 2 * c 4))
    let ex : ℝ → Op m → Op m := fun t A => NormedSpace.exp ((t : ℂ) • A)
    (∀ z : ℂ, (z = 1 ∨ z = -1) → (c 0 * c 1 * c 3 * c 4) * P4 z = z • P4 z) ∧
    (∀ y : ℂ, (y = Complex.I ∨ y = -Complex.I) → (c 2 * c 4) * P2 y = y • P2 y) ∧
    G4 *ᵥ Ψ = (2 : ℂ) • ((ex (Real.pi / 4) (c 2 * c 5) * P2 Complex.I * P4 1) *ᵥ Ψ) ∧
    G4 *ᵥ Ψ = (2 : ℂ) • ((Complex.I • (ex (Real.pi / 2) (c 0 * c 1) * ex (Real.pi / 2) (c 2 * c 3) *
      ex (Real.pi / 4) (c 2 * c 5)) * P2 Complex.I * P4 (-1)) *ᵥ Ψ) ∧
    G4 *ᵥ Ψ = (2 : ℂ) • ((Complex.I • (ex (Real.pi / 2) (c 0 * c 1) * ex (Real.pi / 2) (c 2 * c 3) *
      ex (-Real.pi / 4) (c 2 * c 5)) * P2 (-Complex.I) * P4 1) *ᵥ Ψ) ∧
    G4 *ᵥ Ψ = (2 : ℂ) • ((ex (-Real.pi / 4) (c 2 * c 5) * P2 (-Complex.I) * P4 (-1)) *ᵥ Ψ) ∧
    (∀ y z : ℂ, (y = Complex.I ∨ y = -Complex.I) → (z = 1 ∨ z = -1) →
      vnorm ((P2 y * P4 z) *ᵥ Ψ) ^ 2 = vnorm Ψ ^ 2 / 4) ∧
    (c 4 + Complex.I • c 5) *ᵥ (G4 *ᵥ Ψ) = 0 := by sorry

end FermionicQC
