-- Prove2me | Theorems.hex_04.hex_61.Thm_RamanujanLiftTower136_Tower_balanced_trace_test
-- name    : RamanujanLiftTower136.Tower.balanced_trace_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:58:56.727487+00:00
-- url     : https://prove2.me/theorems/0461d82d-b253-5ee9-b739-0cf865c935ed
-- title:
--   Trace test of (7.2): $(\pi_1+\pi_2)^2\le68p\iff\varepsilon_0^{-1}\le\pi_1/\sqrt p\le\varepsilon_0$
-- statement:
--   This formalizes the tests in the generator search (7.2) of Lemma 7.1 and the equivalence the source proves for the trace test.
--
--   1. **Norm and trace of $a+b\omega$.** With $\omega=(1+\sqrt{17})/2$ and its conjugate $\omega'=(1-\sqrt{17})/2$, for real $a,b$:
--   $$(a+b\omega)(a+b\omega')=a^2+ab-4b^2,\qquad (a+b\omega)+(a+b\omega')=2a+b .$$
--   So the test $a^2+ab-4b^2=p$ in (7.2) is the norm equation $N_{F/\mathbb Q}(\pi)=p$, and $2a+b$ is the trace.
--
--   2. **The trace window.** Let $\varepsilon_0=4+\sqrt{17}$, so $\varepsilon_0^{-1}=\sqrt{17}-4$ and $\varepsilon_0+\varepsilon_0^{-1}=2\sqrt{17}$. For $x>0$,
--   $$x+x^{-1}\le2\sqrt{17}\iff\varepsilon_0^{-1}\le x\le\varepsilon_0 .$$
--
--   3. **The trace test.** For $p>0$ and $x>0$, put $\pi_1=\sqrt p\,x$ and $\pi_2=\sqrt p\,x^{-1}$, so that $\pi_1\pi_2=p$. Then
--   $$(\pi_1+\pi_2)^2\le68p\iff\varepsilon_0^{-1}\le x\le\varepsilon_0 .$$
--   Thus the trace bound $(2a+b)^2\le 68p$ is exactly the balance condition (7.1) $\varepsilon_0^{-1}\sqrt p\le\pi_i\le\varepsilon_0\sqrt p$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.1, proof of Lemma 7.1, equation (7.2) and: 'To interpret the trace bound, put x = π1/√p > 0, so π2/√p = x^{-1}. Since ε0 + ε0^{-1} = 2√17, we have (π1+π2)^2 ≤ 68p ⟺ x + x^{-1} ≤ 2√17 ⟺ ε0^{-1} ≤ x ≤ ε0.'

import Mathlib

theorem RamanujanLiftTower136.Tower.balanced_trace_test :
    (∀ a b : ℝ,
      (a + b * ((1 + Real.sqrt 17) / 2)) * (a + b * ((1 - Real.sqrt 17) / 2)) = a ^ 2 + a * b - 4 * b ^ 2 ∧
      (a + b * ((1 + Real.sqrt 17) / 2)) + (a + b * ((1 - Real.sqrt 17) / 2)) = 2 * a + b) ∧
    (∀ x : ℝ, 0 < x →
      (x + x⁻¹ ≤ 2 * Real.sqrt 17 ↔ Real.sqrt 17 - 4 ≤ x ∧ x ≤ 4 + Real.sqrt 17)) ∧
    (∀ p x : ℝ, 0 < p → 0 < x →
      ((Real.sqrt p * x + Real.sqrt p * x⁻¹) ^ 2 ≤ 68 * p ↔
        Real.sqrt 17 - 4 ≤ x ∧ x ≤ 4 + Real.sqrt 17)) := by sorry
