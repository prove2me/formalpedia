-- Prove2me | Theorems.hex_0f.hex_cc.Thm_RamanujanLiftTower136_Tower_balanced_generator_box
-- name    : RamanujanLiftTower136.Tower.balanced_generator_box
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:02.11766+00:00
-- url     : https://prove2.me/theorems/0fcc8b0e-3145-579e-9a00-219fad75f416
-- title:
--   Lemma 7.1 / (7.2): balanced generators lie in $|a|,|b|\le20\lceil\sqrt p\rceil$; norm and trace tests imply total positivity
-- statement:
--   This formalizes two claims in the proof of Lemma 7.1 about the finite search (7.2) for a balanced generator $\pi=a+b\omega$ of $P$, where $\omega=(1+\sqrt{17})/2$ and $\varepsilon_0=4+\sqrt{17}$.
--
--   **Statement.**
--
--   1. **Balanced generators lie in the search box.** Let $a,b\in\mathbb Z$ and write the two real embeddings of $\pi=a+b\omega$ as
--   $$\pi_1=a+b\tfrac{1+\sqrt{17}}2,\qquad \pi_2=a+b\tfrac{1-\sqrt{17}}2 .$$
--   If both are balanced, $\varepsilon_0^{-1}\sqrt p\le\pi_i\le\varepsilon_0\sqrt p$ (note $\varepsilon_0^{-1}=\sqrt{17}-4$), then
--   $$|a|\le20\lceil\sqrt p\rceil,\qquad |b|\le20\lceil\sqrt p\rceil .$$
--   So the box in (7.2) contains every balanced generator.
--
--   2. **The first two tests imply total positivity.** If $a^2+ab-4b^2=p>0$ and $2a+b>0$, then $\pi_1>0$ and $\pi_2>0$.
--
--   The source obtains part 1 "by solving for $a,b$ from their two embeddings". Part 2 holds because $\pi_1\pi_2=a^2+ab-4b^2$ and $\pi_1+\pi_2=2a+b$.
--
--   **Formalization Note** The two embeddings are written explicitly as real numbers; $p$ is a natural number in part 1 and an arbitrary positive real in part 2.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.1, proof of Lemma 7.1: 'Write π = a + bω. Search |a|, |b| ≤ 20⌈√p⌉ and test a^2 + ab − 4b^2 = p, 2a + b > 0, ... (7.2). Balanced generators occur in this box, by solving for a, b from their two embeddings. The first two tests imply total positivity.'

import Mathlib

theorem RamanujanLiftTower136.Tower.balanced_generator_box :
    (∀ (p : ℕ) (a b : ℤ),
      (Real.sqrt 17 - 4) * Real.sqrt p ≤ a + b * ((1 + Real.sqrt 17) / 2) →
      a + b * ((1 + Real.sqrt 17) / 2) ≤ (4 + Real.sqrt 17) * Real.sqrt p →
      (Real.sqrt 17 - 4) * Real.sqrt p ≤ a + b * ((1 - Real.sqrt 17) / 2) →
      a + b * ((1 - Real.sqrt 17) / 2) ≤ (4 + Real.sqrt 17) * Real.sqrt p →
      |a| ≤ 20 * ⌈Real.sqrt p⌉ ∧ |b| ≤ 20 * ⌈Real.sqrt p⌉) ∧
    (∀ (p a b : ℝ), 0 < p → a ^ 2 + a * b - 4 * b ^ 2 = p → 0 < 2 * a + b →
      0 < a + b * ((1 + Real.sqrt 17) / 2) ∧ 0 < a + b * ((1 - Real.sqrt 17) / 2)) := by sorry
