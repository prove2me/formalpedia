-- Prove2me | Theorems.hex_2c.hex_21.Thm_RamanujanLiftTower136_Tower_class_number_arithmetic
-- name    : RamanujanLiftTower136.Tower.class_number_arithmetic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:14:45.376403+00:00
-- url     : https://prove2.me/theorems/2c21ea44-32af-523d-ba55-fa05a510a487
-- title:
--   Prop 3.3 arithmetic: Minkowski bound $\sqrt{17}/2<2.1$, $\eta\rho=2$, $N(\varepsilon_0)=-1$, and sign patterns of $\pm1,\pm\varepsilon_0$
-- statement:
--   This collects the numerical facts in the class-group part of the proof of Proposition 3.3 for $F=\mathbb Q(\sqrt{17})$.
--
--   1. **Minkowski bound.** $\sqrt{17}/2<2.1$. So every ordinary ideal class contains an integral ideal of norm $1$ or $2$.
--
--   2. **The primes above 2 are principal.** The generators $\eta=(5+\sqrt{17})/2$ and $\rho=(5-\sqrt{17})/2$ of $Q$ and $Q'$ satisfy
--   $$\eta\rho=2,$$
--   so each has norm $N_{F/\mathbb Q}(\eta)=N_{F/\mathbb Q}(\rho)=2$ (its two real embeddings are $\eta$ and $\rho$). Hence the ordinary class number is one.
--
--   3. **The fundamental unit.** For $\varepsilon_0=4+\sqrt{17}$,
--   $$N(\varepsilon_0)=(4+\sqrt{17})(4-\sqrt{17})=-1,\qquad \varepsilon_0+\varepsilon_0^{-1}=2\sqrt{17},\qquad \varepsilon_0-\varepsilon_0^{-1}=8<2\sqrt{17}.$$
--   These are the inequalities used in the unit-gap argument.
--
--   4. **Sign patterns.** For any nonzero real numbers $x,y$ (the two embeddings of a nonzero element), one of the multipliers $1,-1,\varepsilon_0,-\varepsilon_0$ makes both embeddings positive. Explicitly, there is $(c,d)\in\{(1,0),(-1,0),(4,1),(-4,-1)\}$ with
--   $$x\,(c+d\sqrt{17})>0,\qquad y\,(c-d\sqrt{17})>0 .$$
--   This is the statement that the sign patterns furnished by $-1$ and $\varepsilon_0$ give every principal ideal a totally positive generator, so the narrow class number is also one.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.6, proof of Proposition 3.3: 'Minkowski's bound ... at most √17/2 < 2.1 ... The two prime ideals of norm 2 are (η) = Q and (ρ) = Q′, both principal'; 'Put ε0 = 4 + r; then N(ε0) = −1 ... ε0 + ε0^{-1} = 2r and ε0 − ε0^{-1} = 8 < 2r'; 'The sign patterns furnished by −1 and ε0 show that every principal ideal has a totally positive generator.'

import Mathlib

theorem RamanujanLiftTower136.Tower.class_number_arithmetic :
    Real.sqrt 17 / 2 < 2.1 ∧
    ((5 + Real.sqrt 17) / 2) * ((5 - Real.sqrt 17) / 2) = 2 ∧
    ((4 + Real.sqrt 17) * (4 - Real.sqrt 17) = -1 ∧
      (4 + Real.sqrt 17) + (4 + Real.sqrt 17)⁻¹ = 2 * Real.sqrt 17 ∧
      (4 + Real.sqrt 17) - (4 + Real.sqrt 17)⁻¹ = 8 ∧ (8 : ℝ) < 2 * Real.sqrt 17) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      ∃ c d : ℤ, ((c = 1 ∧ d = 0) ∨ (c = -1 ∧ d = 0) ∨ (c = 4 ∧ d = 1) ∨ (c = -4 ∧ d = -1)) ∧
        0 < x * (c + d * Real.sqrt 17) ∧ 0 < y * (c - d * Real.sqrt 17)) := by sorry
