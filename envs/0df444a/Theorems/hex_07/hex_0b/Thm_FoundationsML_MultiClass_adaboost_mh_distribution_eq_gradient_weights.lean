-- Prove2me | Theorems.hex_07.hex_0b.Thm_FoundationsML_MultiClass_adaboost_mh_distribution_eq_gradient_weights
-- name    : FoundationsML.MultiClass.adaboost_mh_distribution_eq_gradient_weights
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:17:43.384222+00:00
-- url     : https://prove2.me/theorems/070b89e9-9d57-4bf7-a3bd-90ebf6794f28
-- title:
--   AdaBoost.MH distribution $D_t$ = normalized weights $e^{-y_i[l]f_t(x_i,l)}/F$ of objective (9.13)
-- statement:
--   This identity shows that the distribution $D_t$ maintained by AdaBoost.MH (Figure 9.1) is the normalized weight vector of the objective $F$ of (9.13) at the current iterate. Together with `adaboost_mh_coordinate_descent_step`, it makes precise the statement of Section 9.3.2 that AdaBoost.MH coincides exactly with coordinate descent applied to $F$.
--
--   Let $S=(x_1,\dots,x_m)$ with $m\ge1$, multi-labels $y_i\in\{-1,+1\}^k$ with $k\ge1$, and base classifiers $h_t:\mathcal X\times[k]\to\{\pm1\}$. Assume $\epsilon_s\notin\{0,1\}$ for all rounds $s<T$. Let $f_t=\sum_{s<t}\alpha_sh_s$ be the score function after $t$ rounds. Then for all $t\le T$ and all pairs $(i,l)$,
--   $$
--   D_t(i,l)=\frac{e^{-y_i[l]f_t(x_i,l)}}{\sum_{i'=1}^m\sum_{l'=1}^ke^{-y_{i'}[l']f_t(x_{i'},l')}}=\frac{e^{-y_i[l]f_t(x_i,l)}}{F(\bar\alpha^{(t)})} .
--   $$
--
--   In the course of the proof, the normalization factor of Figure 9.1 is shown to satisfy $F(\bar\alpha^{(t+1)})=Z_t\,F(\bar\alpha^{(t)})$, with $Z_t=2\sqrt{\epsilon_t(1-\epsilon_t)}$.
--
--   **Formalization Note** AdaBoost.MH is defined in `Definitions.Def_FoundationsML_MultiClass_AdaBoostMH`. Labels are real numbers in $\{\pm1\}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.2, objective (9.13) (p. 222) and Figure 9.1 (p. 223)

import Mathlib
import Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH

open FoundationsML.Boosting

namespace FoundationsML.MultiClass

theorem adaboost_mh_distribution_eq_gradient_weights {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (Y : Fin m → Fin k → ℝ) (hY : ∀ i l, Y i l = 1 ∨ Y i l = -1)
    (T : ℕ) (h : ℕ → X × Fin k → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, MHEpsilon S Y h t ≠ 0 ∧ MHEpsilon S Y h t ≠ 1) :
    ∀ t ≤ T, ∀ q : Fin m × Fin k, MHDist S Y h t q =
      Real.exp (-(Y q.1 q.2 * MHEnsemble S Y h t (S q.1, q.2))) /
        ∑ q' : Fin m × Fin k, Real.exp (-(Y q'.1 q'.2 * MHEnsemble S Y h t (S q'.1, q'.2))) := by sorry

end FoundationsML.MultiClass
