-- Prove2me | Theorems.hex_45.hex_0d.Thm_BoundInfo_proposition_E_3
-- name    : BoundInfo.proposition_E_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:37.046239+00:00
-- url     : https://prove2.me/theorems/450d9841-4145-59a4-80ad-eabd4fe909c8
-- title:
--   Proposition E.3: $J$ is not a degradation of $Z$
-- statement:
--   No stochastic channel $\rho:Z\to\{0,1\}$ applied to the Table I source reproduces the slices $A,B$.
--
--   Differences from the source:
--   - encoding: a channel Z → J reproducing the slices A, B → IsChannel ρ ∧ degrade tableI ρ = sourceJ; reason: the slices of the processed source are ∑_z ρ(z, j) M_z (E.5)
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Proposition E.3, p. 12

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Proposition E.3 (`J` is not a degradation of `Z`), arXiv:2607.25838v2, p. 12: no stochastic
channel `Z → J` applied to the Table I source reproduces the slices `A, B`. -/
theorem proposition_E_3 :
    ¬ ∃ ρ : Option (Fin 2) → Fin 2 → ℝ, IsChannel ρ ∧ degrade tableI ρ = sourceJ := by sorry

end BoundInfo
