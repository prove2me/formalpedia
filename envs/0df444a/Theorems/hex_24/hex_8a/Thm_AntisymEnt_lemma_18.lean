-- Prove2me | Theorems.hex_24.hex_8a.Thm_AntisymEnt_lemma_18
-- name    : AntisymEnt.lemma_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:16.60893+00:00
-- url     : https://prove2.me/theorems/248a8180-a957-538c-9762-3828208f691e
-- title:
--   Lemma 18 (corrected: $Q$-overlaps doubled, sign of the $[211]$ one) — the overlaps $\operatorname{Tr}\rho_y^\Gamma\Psi$, $\operatorname{Tr}\rho_y^\Gamma Q$, $\operatorname{Tr}\rho_y^\Gamma\mathbb P$
-- statement:
--   Let $\Gamma$ be the partial transpose with respect to the cut $AB:A'B'$, $\rho_y$ the states (A5)-(A7), and $\Psi$, $Q$, $\mathbb P$ the projections of Lemma 17 (with $Q$ the corrected projection). Then
--   $$\operatorname{Tr}\rho^\Gamma_{[1111]}\Psi=\frac2{d(d-1)},\quad\operatorname{Tr}\rho^\Gamma_{[22]}\Psi=\frac2{d(d-1)},\quad\operatorname{Tr}\rho^\Gamma_{[211]}\Psi=-\frac2{d(d-1)},$$
--   $$\operatorname{Tr}\rho^\Gamma_{[1111]}Q=-\frac{4(d+1)}{d(d-2)},\quad\operatorname{Tr}\rho^\Gamma_{[22]}Q=\frac2d,\quad\operatorname{Tr}\rho^\Gamma_{[211]}Q=\frac4{d(d-2)},$$
--   and $\operatorname{Tr}\rho^\Gamma_y\mathbb P=1-\operatorname{Tr}\rho^\Gamma_y\Psi-\operatorname{Tr}\rho^\Gamma_yQ$. The $[1111]$ values are for $d\ge4$, the others for $d\ge3$.
--
--   Differences from the source:
--   - correction: Tr ρ^Γ_y Q = −2(d+1)/(d(d−2)), 1/d, −2/(d(d−2)) for y = [1111], [22], [211] → Tr ρ^Γ_y Q = −4(d+1)/(d(d−2)), 2/d, 4/(d(d−2)) for the projection Q of Lemma 17; reason: "Q as in Lemma 17" is the rank-(d²−1) projection, i.e. twice the printed operator (Lemma 17 correction), which doubles every Q-overlap; independently the printed sign of the [211] value is wrong: the proof's own formula (2/(d−2)) t_y − (2/(d(d−2))) Tr ρ_y(F⊗F) with t_[211] = 0 and Tr ρ_[211](F⊗F) = −1 gives +2/(d(d−2)) for the printed operator, as does the expansion of ρ^Γ_[211] on p. 11. Numerical check (d = 3, 4, 5): −2.5, 0.5, 0.5 at d = 4 and −1.6, 0.4, 0.2667 at d = 5 for the projection
--   - encoding: ρ_[1111] for unspecified d → d ≥ 4 for the [1111] values, d ≥ 3 for the others; reason: ρ_[1111] is undefined at d = 3 (P_[1111] = 0)
--   - reading: "the expectations of ℙ are determined by" the identity → the identity Tr ρ^Γ_y ℙ = 1 − Tr ρ^Γ_y Ψ − Tr ρ^Γ_y Q stated for each y; reason: the parenthetical is part of the lemma; it is an equation between the stated traces
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 18, p. 21

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 18** (arXiv:0910.4151v5, p. 21; corrected `Q`-overlaps). With `Γ` the partial transpose
of the `A'B'` factors, `ρ_y` the states (A5)-(A7) and `Ψ, Q, ℙ` as in Lemma 17 (`Q` the corrected
projection): `Tr ρ_y^Γ Ψ = 2/(d(d−1)), 2/(d(d−1)), −2/(d(d−1))` and
`Tr ρ_y^Γ Q = −4(d+1)/(d(d−2)), 2/d, 4/(d(d−2))` for `y = [1111], [22], [211]` (printed:
`−2(d+1)/(d(d−2)), 1/d, −2/(d(d−2))`), and `Tr ρ_y^Γ ℙ = 1 − Tr ρ_y^Γ Ψ − Tr ρ_y^Γ Q`. Clauses with
`[1111]` are for `d ≥ 4`, the others for `d ≥ 3`. -/
theorem lemma_18 :
    (∀ d : ℕ, 3 ≤ d →
      (ptransposeWW (rhoY d .d22) * psiProj d).trace = 2 / ((d : ℂ) * ((d : ℂ) - 1)) ∧
      (ptransposeWW (rhoY d .d211) * psiProj d).trace = -2 / ((d : ℂ) * ((d : ℂ) - 1)) ∧
      (ptransposeWW (rhoY d .d22) * qProj d).trace = 2 / (d : ℂ) ∧
      (ptransposeWW (rhoY d .d211) * qProj d).trace = 4 / ((d : ℂ) * ((d : ℂ) - 2))) ∧
    (∀ d : ℕ, 4 ≤ d →
      (ptransposeWW (rhoY d .d1111) * psiProj d).trace = 2 / ((d : ℂ) * ((d : ℂ) - 1)) ∧
      (ptransposeWW (rhoY d .d1111) * qProj d).trace =
        -(4 * ((d : ℂ) + 1)) / ((d : ℂ) * ((d : ℂ) - 2))) ∧
    (∀ (d : ℕ) (y : Diag), 3 ≤ d → (y = .d1111 → 4 ≤ d) →
      (ptransposeWW (rhoY d y) * pProj d).trace =
        1 - (ptransposeWW (rhoY d y) * psiProj d).trace -
          (ptransposeWW (rhoY d y) * qProj d).trace) := by sorry

end AntisymEnt
