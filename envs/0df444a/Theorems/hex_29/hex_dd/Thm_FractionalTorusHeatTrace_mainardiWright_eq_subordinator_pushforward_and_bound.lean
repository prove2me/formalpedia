-- Prove2me | Theorems.hex_29.hex_dd.Thm_FractionalTorusHeatTrace_mainardiWright_eq_subordinator_pushforward_and_bound
-- name    : FractionalTorusHeatTrace.mainardiWright_eq_subordinator_pushforward_and_bound
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T14:53:58.218233+00:00
-- url     : https://prove2.me/theorems/29ddbe73-d0c4-5dde-af80-f4015d7cf298
-- title:
--   Mainardi-Wright subordinator pushforward identity and global polynomial remainder bound ($\beta \in (0, 1)$)
-- statement:
--   Let $\beta \in (0, 1)$, and let $M_\beta(r) = \sum_{n=0}^\infty \frac{(-r)^n}{n!\,\Gamma(1 - \beta - n\beta)}$ be the Mainardi-Wright function, with subtracted Taylor remainder $R_{\beta,K}(r) = M_\beta(r) - \sum_{n=0}^{K-1} \frac{(-r)^n}{n!\,\Gamma(1 - \beta - n\beta)}$ for $K \in \mathbb{N}$. Let $p : \mathbb{R} \to \mathbb{R}$ denote the Fourier-inversion density of the one-sided $\beta$-stable subordinator:
--
--   $$
--   p(u) = \frac{1}{\pi}\operatorname{Re}\int_0^\infty \exp\!\left(-i\eta u - \eta^\beta e^{-i\pi\beta/2}\right) d\eta.
--   $$
--
--   Then:
--   1. $M_\beta : \mathbb{R} \to \mathbb{R}$ is continuous on $\mathbb{R}$.
--   2. For every $r > 0$, $M_\beta(r) = \beta^{-1} r^{-1/\beta - 1} p(r^{-1/\beta})$.
--   3. For every $r > 0$, $M_\beta(r) \ge 0$.
--   4. For every $K \in \mathbb{N}$, there exists $C > 0$ such that $|R_{\beta,K}(r)| \le C\,r^K$ for all $r > 0$.
--
--   **Formalization Note** For $K = 0$, the subtracted sum `Finset.range 0` is empty and equals $0$, so $R_{\beta,0}(r) = M_\beta(r)$. Under the total real Gamma convention ($\Gamma(x) = 0$ at non-positive integers and division by zero returning $0$), summands where $1 - \beta - n\beta \in \mathbb{Z}_{\le 0}$ vanish automatically.
-- source:
--   Supporting lemma (9A) for FractionalTorusHeatTrace.time_fractional_mittag_leffler_scale_split; Mainardi 1996

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem mainardiWright_eq_subordinator_pushforward_and_bound
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ β : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))).re
    Continuous (mainardiWright β) ∧
    (∀ r : ℝ, 0 < r →
      mainardiWright β r = β⁻¹ * r ^ (-(1 / β) - 1) * p (r ^ (-(1 / β)))) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ mainardiWright β r) ∧
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      |mainardiWrightRemainder β K r| ≤ C * r ^ K) := by sorry

end FractionalTorusHeatTrace
