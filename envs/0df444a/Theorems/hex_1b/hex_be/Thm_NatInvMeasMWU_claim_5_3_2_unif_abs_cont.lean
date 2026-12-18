-- Prove2me | Theorems.hex_1b.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_unif_abs_cont
-- name    : NatInvMeasMWU.claim_5_3_2_unif_abs_cont
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:58.222514+00:00
-- url     : https://prove2.me/theorems/1bbeeb2f-d538-5528-b082-f705d7bc4f2c
-- title:
--   Claim 5.3.2: uniform absolute continuity of preimages of Lebesgue measure for the MWU map
-- statement:
--   Let $f = f_{MW}$ be the MWU map $f(x) = \dfrac{x}{x + (1-x)e^{a(x-b)}}$ on $[0,1]$, with parameters in the range of Claim 5.3.2, $27.5 \le a \le 40$ and $1/4 \le b \le 1/2$, and let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ be its conjugate on $\mathbb R$, with critical points $y_l < y_r$ and fixed point $y_f$. Assume the two Misiurewicz-type coincidences
--
--   $$
--   F^2(y_r) = y_l, \qquad F^3(y_l) = y_f .
--   $$
--
--   Then Lebesgue measure $\lambda$ on $[0,1]$ has uniformly absolutely continuous preimages on a set of positive measure: there is $X \subseteq [0,1]$ with $\lambda(X) > 0$ such that for every $\varepsilon > 0$ there is $\eta > 0$ with
--
--   $$
--   \lambda(S) < \eta \quad\Longrightarrow\quad \lambda\bigl(X \cap f^{-n}(S)\bigr) \le \varepsilon \quad\text{for every measurable } S \subseteq [0,1] \text{ and every } n \ge 0 .
--   $$
--
--   One may take for $X$ the core interval, the image under $y \mapsto x = (1+e^{-ay})^{-1}$ of $[F(y_r), F(y_l)]$. This is Misiurewicz's Proposition (3.8) for the map at hand: the critical orbits are finite and land on the repelling fixed point $y_f$, and $F$ has negative Schwarzian derivative, so preimages of small sets stay small uniformly in $n$. Combined with the Cesàro-average argument it yields the absolutely continuous invariant measure of Claim 5.3.2.
--
--   **Formalization Note** $\varepsilon,\eta \in [0,\infty]$; the set $X$ is existentially quantified (no measurability requirement is needed for the downstream use).
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Proposition (3.8), p. 30; applied to the MWU map of arXiv:2607.21805v1, Claim 5.3.2 (pp. 14-15)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_unif_abs_cont (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∃ X : Set unitInterval, volume X ≠ 0 ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set unitInterval, MeasurableSet S →
        volume S < η → ∀ n : ℕ, volume (X ∩ (fMWI a b)^[n] ⁻¹' S) ≤ ε := by sorry

end NatInvMeasMWU
