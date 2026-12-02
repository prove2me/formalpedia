-- Prove2me | Theorems.hex_3a.hex_55.Thm_MFIrrev_Equilibrium_barrier_isControl
-- name    : MFIrrev.Equilibrium.barrier_isControl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:25:39.677952+00:00
-- url     : https://prove2.me/theorems/3a551559-511e-538b-8353-398e27de1d80
-- title:
--   The barrier control $I^\star$ is adapted, nondecreasing and right-continuous
-- statement:
--   Work in the setting of Section 2. For barriers $a=(a_1,a_2)$ and an initial capacity $x$, let $I^\star$ be the barrier control (4.11),
--
--   $$I^\star_t=0\vee\sup_{0\le s\le t}\Big(\ln\frac{a_{\varepsilon_s}}{x}+\int_0^s\big(\delta+\tfrac12\sigma^2_{\varepsilon_u}\big)du-\int_0^s\sigma_{\varepsilon_u}dB_u\Big),\qquad t\ge0,$$
--
--   Then $I^\star$ belongs to the class $\mathcal M$ of p. 6: it is $\mathbb F$-adapted, nonnegative, and its paths are nondecreasing and right-continuous (with $I^\star_{0-}=0$, so $I^\star_0>0$ is an initial jump).
--
--   This is the first sentence of the admissibility step in the proof of Proposition 4.1: “Clearly, $I^\star$ is $\mathbb F$-adapted, it has right-continuous and nondecreasing paths”.
--
--   **Formalization Note** `IsControl` is the platform predicate for $\mathcal M$. Adaptedness uses that $M$ and $\int_0^s\sigma^2_{\varepsilon_u}du$ are adapted and that the running supremum of the right-continuous integrand equals a supremum over countably many times.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, step 'Admissibility of I*', p. 25

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem barrier_isControl (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (x : ℝ) :
    IsControl S (barrier m S a x) := by sorry
end MFIrrev.Equilibrium
