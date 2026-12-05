-- Prove2me | Theorems.hex_42.hex_f4.Thm_StochKolmogorov_Extinct_uniform_box_persistence
-- name    : StochKolmogorov.Extinct.uniform_box_persistence
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T06:54:28.156648+00:00
-- url     : https://prove2.me/theorems/42f46124-341c-5207-a1dc-231d940dd965
-- title:
--   Uniform persistence in a box from a compact interior set (5.15)
-- statement:
--   Under Assumption 1.1, for every compact set $K\subset\mathbb{R}^{n,\circ}_+$, every time $T\ge 0$ and every $\varepsilon>0$ there is $\lambda>0$ such that for every $y\in K$,
--   $$\mathbb{P}_y\{\lambda\le X_i(t)\le \lambda^{-1}\ \text{for all } t\in[0,T] \text{ and all } i\}\ \ge\ 1-\varepsilon.$$
--   This is (5.15) of the source, which bounds the coordinates below by $\lambda$; the upper bound $\lambda^{-1}$ is added and also holds because the paths are continuous and do not explode.
-- source:
--   Hening and Nguyen, Coexistence and extinction for stochastic Kolmogorov systems, Ann. Appl. Probab. 28 (2018); arXiv:1704.06984v1, Section 5, proof of Theorem 5.1, p. 24, (5.15)

import Mathlib
import Definitions.hex_45.hex_22.Def_StochKolmogorov_Extinct_Extinction

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace StochKolmogorov.Extinct

open EthierKurtz

theorem uniform_box_persistence {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n) (hX : IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : Assumption11 C c γb) :
    ∀ K : Set (SDEState n), IsCompact K → K ⊆ openOrthant n →
      ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∃ lam : ℝ, 0 < lam ∧ ∀ y ∈ K,
          1 - ENNReal.ofReal ε ≤
            P {ω | ∀ t : ℝ≥0, t ≤ T → ∀ i, lam ≤ X y t ω i ∧ X y t ω i ≤ lam⁻¹} := by sorry

end StochKolmogorov.Extinct
