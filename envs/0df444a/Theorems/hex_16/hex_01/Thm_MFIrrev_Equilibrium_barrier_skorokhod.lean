-- Prove2me | Theorems.hex_16.hex_01.Thm_MFIrrev_Equilibrium_barrier_skorokhod
-- name    : MFIrrev.Equilibrium.barrier_skorokhod
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:01:00.823179+00:00
-- url     : https://prove2.me/theorems/1601737c-894d-5ae1-8da8-84190ebfbe80
-- title:
--   Skorokhod reflection property of the barrier control
-- statement:
--   Work in the setting of Section 2. Let $a=(a_1,a_2)$ with $a_j>0$, let $x>0$, and let $I^\star$ be the barrier (reflection) control (4.11),
--
--   $$I^\star_t=\max\Big\{0,\ \sup_{0\le s\le t}\Big(\ln\frac{a_{\varepsilon_s}}{x}+\delta s+\tfrac12\int_0^s\sigma^2_{\varepsilon_u}du-\int_0^s\sigma_{\varepsilon_u}dB_u\Big)\Big\},$$
--
--   with controlled capacity $X^\star=X^{I^\star}$ given by (2.4). Then $(X^\star,I^\star)$ solves the Skorokhod reflection problem at the regime-dependent barrier $a_{\varepsilon_t}$:
--
--   1. **reflection:** $X^\star_t\ge a_{\varepsilon_t}$ for every $t\ge0$ and every sample path;
--   2. **minimality:** for every sample path, the Stieltjes measure $d e^{I^\star_t}$ on $[0,\infty)$, including the initial jump at $t=0$, gives zero mass to the set $\{t\ge0: X^\star_t>a_{\varepsilon_t}\}$. In other words, the control acts only when the capacity sits exactly on the barrier.
--
--   This is the property that $I^\star$ is flat off the barrier, used in the proof of Proposition 4.1 (equation (A.7)) to turn the verification inequality into an equality along the optimal policy. Because $w_y=\kappa$ below the barrier, the cost of every push of the control is matched exactly by the gain in $w$.
--
--   **Formalization Note** The Stieltjes measure of $t\mapsto e^{I^\star_t}$ (extended by $1$ for $t<0$) is `expMeasure`. The statement holds pathwise, for every $\omega$, using only right-continuity of the regime path and continuity of the Itô integral.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, barrier policy (4.11) and Appendix A, proof of Proposition 4.1, p. 26, eq. (A.7): 'I^⋆ is flat off {t ≥ 0 : X^⋆_{t−} ≤ a^⋆_{ε_t}}'

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem barrier_skorokhod (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (x : ℝ) (hx : 0 < x) :
    (∀ (t : ℝ≥0) (ω : Ω), a (S.ε t ω) ≤ X m S x (barrier m S a x) t ω) ∧
    (∀ ω : Ω, expMeasure (barrier m S a x) ω
      {t : ℝ | 0 ≤ t ∧ a (S.ε t.toNNReal ω) < X m S x (barrier m S a x) t.toNNReal ω} = 0) := by sorry
end MFIrrev.Equilibrium
