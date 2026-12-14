-- Prove2me | Theorems.hex_2f.hex_75.Thm_PbitQKD_rhoH_partial_transpose_invariant
-- name    : PbitQKD.rhoH_partial_transpose_invariant
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:06.342692+00:00
-- url     : https://prove2.me/theorems/2f75755b-d0fa-5d20-a88f-ecf8bdfc9d0d
-- title:
--   Sec. IV (corrected: Eq. (14) Bell states) — $\rho_H=\rho_H^{T_2}$ at $p=\sqrt2/(1+\sqrt2)$, $\kappa=0$, so $\rho_H$ is PPT
-- statement:
--   Let $p^*=\sqrt2/(1+\sqrt2)$. Then (a) $\rho_H(p^*,0)^{T_{BB'}}=\rho_H(p^*,0)$, where $T_{BB'}$ is the partial transpose, in the computational basis, of Bob's systems $B$ and $B'$; and (b) $\rho_H(p^*,0)^{T_{BB'}}$ is positive semidefinite, i.e. $\rho_H(p^*,0)$ is PPT.
--
--   Differences from the source:
--   - correction: Eq. (14) prints |ψ_{2,3}⟩ = (|01⟩ ± |01⟩)/√2 → bell 2, bell 3 = (|01⟩ ± |10⟩)/√2 (the Bell states); reason: evidence: Eq. (19) requires |00⟩, |11⟩, ψ2, ψ3 orthonormal and the operational branches (σx_B Φ = ψ2) need the Bell states; the printed vectors are 0 and √2|01⟩, not a Bell basis
--   - reading: T2, the partial transpose of the second system → ptBob: transpose of Bob's party BB′ (B and B′ together) of the cut AA′ : BB′; reason: the second party of the bipartition; transposing B alone or B′ alone does not fix ρH (minimum eigenvalue −0.0732), transposing BB′ does
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Sec. IV, ρH = ρH^T2 at p = √2/(1+√2), κ = 0 (p. 11), p. 11

import Mathlib
import Definitions.hex_df.hex_7a.Def_PbitQKD_RhoH

open Matrix
open scoped ComplexOrder

namespace PbitQKD

/-- **Sec. IV, `ρ_H = ρ_H^{T_2}` at `p = √2/(1+√2)`, `κ = 0`** (Horodecki, Horodecki, Horodecki,
Leung, Oppenheim, arXiv:quant-ph/0608195v4, p. 11). With `p* = √2/(1 + √2)`:
(a) `ρ_H(p*, 0)` equals its partial transpose on Bob's systems `BB'`;
(b) in particular `ρ_H(p*, 0)` is PPT: its partial transpose on `BB'` is positive semidefinite. -/
theorem rhoH_partial_transpose_invariant :
    ptBob (rhoH (Real.sqrt 2 / (1 + Real.sqrt 2)) 0) = rhoH (Real.sqrt 2 / (1 + Real.sqrt 2)) 0 ∧
    (ptBob (rhoH (Real.sqrt 2 / (1 + Real.sqrt 2)) 0)).PosSemidef := by sorry

end PbitQKD
