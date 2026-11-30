-- Prove2me | Theorems.hex_3d.hex_04.Thm_RamanujanLiftTower136_Tower_scalar_ideles_principal
-- name    : RamanujanLiftTower136.Tower.scalar_ideles_principal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:52:17.49314+00:00
-- url     : https://prove2.me/theorems/3d0478d5-01c2-427b-9cde-308635a9967d
-- title:
--   Prop 5.1: every finite scalar idele is $b\cdot u$ with $b\in F^\times$ (prescribed valuations)
-- statement:
--   This formalizes the step in the proof of Proposition 5.1 that the central action is trivial: "Since the ordinary ideal class group of $F$ is trivial, each finite scalar idele $a=(a_R)_R$ can be written $a=bu$ with $b\in F^\times$ and $u\in\prod_R\mathcal O_{F,R}^\times$."
--
--   **Setting.** For each finite place $R$ of $F=\mathbb Q(\sqrt{17})$ (a nonzero prime ideal of $\mathcal O_F$), let $v_R$ be the $R$-adic valuation, written multiplicatively, so a uniformizer has value $e^{-1}$. A finite scalar idele $a=(a_R)$ has $a_R\in\mathcal O_{F,R}^\times$ for almost all $R$. It is determined up to $\prod_R\mathcal O_{F,R}^\times$ by its exponent vector $e(R)=\operatorname{ord}_R(a_R)$, which is finitely supported.
--
--   **Statement.** For every finitely supported $e:\{\text{finite places}\}\to\mathbb Z$ there is $b\in F^\times$ with
--   $$v_R(b)=\exp(-e(R))\quad\text{for every finite place }R,\qquad\text{i.e. }\operatorname{ord}_R(b)=e(R).$$
--
--   Consequently $u=b^{-1}a$ has $\operatorname{ord}_R(u_R)=0$ at every $R$, so $u\in\prod_R\mathcal O_{F,R}^\times$ and $a=bu$. Multiplication by $b$ is absorbed by $D^\times$ on the left and $u$ lies in every $U_n$, so scalar ideles act trivially on the class sets $\mathrm{Cl}(E_n)$.
--
--   **Formalization Note** Places are `HeightOneSpectrum OF`, $v_R$ is Mathlib's `HeightOneSpectrum.valuation`, and finitely supported exponent vectors are `Place →₀ ℤ`.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 5, proof of Proposition 5.1: 'The central action is trivial as well. Since the ordinary ideal class group of F is trivial, each finite scalar idele a = (a_R)_R can be written a = bu with b ∈ F^× and u ∈ ∏_R O^×_{F,R}.'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem scalar_ideles_principal :
    ∀ e : Place →₀ ℤ, ∃ b : F, b ≠ 0 ∧ ∀ R : Place, R.valuation F b = WithZero.exp (-(e R)) := by sorry
end RamanujanLiftTower136.Tower
