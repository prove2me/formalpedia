-- Prove2me | Theorems.hex_1c.hex_1b.Thm_ConstGapCircuits_CG_circle_triangle_gap
-- name    : ConstGapCircuits.CG.circle_triangle_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:16:13.525208+00:00
-- url     : https://prove2.me/theorems/1c1b5a5e-dfcf-5fa2-babd-4e3093a84216
-- title:
--   Local gap $5/4$ on every Pauli circle triangle
-- statement:
--   Let $n\ge1$, $\rho$ a continuous unitary representation of $\mathrm{SU}(2^n)$, and $P,Q$ anticommuting Pauli strings with phase-free product $R$. For each string $S$ let $F_S=1-\Pi(\rho|H_S)$ with $H_S=\{e^{i\theta S}\}$ the full circle subgroup. Then
--
--   $$(F_P+F_Q+F_R)^2\succeq\tfrac54\,(F_P+F_Q+F_R).$$
--
--   This is the local gap $\Delta_\Theta=5/4$ of Lemma 3.13 of the source ([HLT25, Corollary 4.2]), applied to the $\mathfrak{su}(2)$-triangle $\{P,Q,R\}$ as in (3.7).
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Lemma 3.13 and eq. (3.7)

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.circle_triangle_gap (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n))
    (p q : Fin n → Fin 4) (hpq : CG.anti p q) :
    let F : (Fin n → Fin 4) → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := fun x =>
      1 - subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles x) ρ
    ((F p + F q + F (CG.pmul p q)) ^ 2 - ((5 / 4 : ℝ) : ℂ) • (F p + F q + F (CG.pmul p q))).PosSemidef := by sorry

end ConstGapCircuits
