-- Prove2me | Theorems.hex_09.hex_45.Thm_BoundInfo_proposition_E_2
-- name    : BoundInfo.proposition_E_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:36.646294+00:00
-- url     : https://prove2.me/theorems/0945c634-6989-5b41-95c1-fd7289ed1eeb
-- title:
--   Proposition E.2: conditional independence would give a channel $Z\to J$ with slices exactly $A,B$
-- statement:
--   If a channel $Z\to\bar Z$ (to any finite alphabet) applied to the Table I source makes $X\perp\!\!\!\perp Y\mid\bar Z$, then there is a channel $\rho:Z\to\{0,1\}$ whose joint slices $\sum_z\rho(z,j)M_z$ are exactly $A$ ($j=0$) and $B$ ($j=1$).
--
--   Differences from the source:
--   - encoding: a channel Z → J whose joint slices are exactly A, B → IsChannel ρ ∧ degrade tableI ρ = sourceJ; reason: the slices of the processed source are N_j = ∑_z ρ(z, j) M_z (E.5)
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Proposition E.2, p. 11

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Proposition E.2 (Conditional independence would imply a simulation of `J`),
arXiv:2607.25838v2, p. 11: if a channel `Z → Z̄` obeyed `X ⊥⊥ Y | Z̄` for the Table I source, then
there would exist a channel `Z → J` whose joint slices are exactly `A, B`. -/
theorem proposition_E_2 {W : Type} [Fintype W] (κ : Option (Fin 2) → W → ℝ)
    (hκ : IsChannel κ) (hind : CondIndep (degrade tableI κ)) :
    ∃ ρ : Option (Fin 2) → Fin 2 → ℝ, IsChannel ρ ∧ degrade tableI ρ = sourceJ := by sorry

end BoundInfo
