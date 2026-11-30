-- Prove2me | Theorems.hex_24.hex_e3.Thm_FoundationsML_MultiClass_adaboost_mh_hamming_error_bound
-- name    : FoundationsML.MultiClass.adaboost_mh_hamming_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:32.904891+00:00
-- url     : https://prove2.me/theorems/24e3827c-013f-50c0-a53f-dde4a990273b
-- title:
--   AdaBoost.MH empirical Hamming error $\le \exp(-2\sum_t(1/2-\epsilon_t)^2)$
-- statement:
--   This is the empirical error bound for AdaBoost.MH (Section 9.3.2), obtained from the observation in the book that AdaBoost.MH coincides with AdaBoost applied to the sample $S'$ of $mk$ binary examples $((x_i,l),y_i[l])$, so that "the theoretical analysis ... presented for AdaBoost in chapter 7 also appl[ies] here".
--
--   Let $S=(x_1,\dots,x_m)$ with $m\ge1$, multi-labels $y_i\in\{-1,+1\}^k$ with $k\ge1$, and base classifiers $h_t:\mathcal X\times[k]\to\{-1,+1\}$ for rounds $t=1,\dots,T$. Let $\epsilon_t\notin\{0,1\}$ be the weighted errors and $f_T=\sum_t\alpha_th_t$ the score function of AdaBoost.MH (Figure 9.1). Then the empirical Hamming error satisfies
--   $$
--   \frac1{mk}\sum_{i=1}^m\sum_{l=1}^k\mathbf 1\big[y_i[l]f_T(x_i,l)\le0\big]\;\le\;\exp\Big(-2\sum_{t=1}^T\big(\tfrac12-\epsilon_t\big)^2\Big).
--   $$
--   Moreover, if $\gamma\ge0$ satisfies $\gamma\le\frac12-\epsilon_t$ for all $t$, then the Hamming error is at most $e^{-2\gamma^2T}$.
--
--   This is Theorem 7.2 transferred to the multi-label setting: under the weak learning condition stated in Section 9.3.2, the Hamming error decreases exponentially in the number of rounds.
--
--   **Formalization Note** AdaBoost.MH is defined independently over pairs $(i,l)$ in `Definitions.Def_FoundationsML_MultiClass_AdaBoostMH`; ``h t`` is the book's $h_{t+1}$. The case $\epsilon_t\in\{0,1\}$ is excluded because $\alpha_t$ is then infinite.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.2, Figure 9.1 and the paragraph after it (p. 223), combined with Theorem 7.2 (p. 149)

import Mathlib
import Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH

open FoundationsML.Boosting

namespace FoundationsML.MultiClass

theorem adaboost_mh_hamming_error_bound {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (Y : Fin m → Fin k → ℝ) (hY : ∀ i l, Y i l = 1 ∨ Y i l = -1)
    (T : ℕ) (h : ℕ → X × Fin k → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, MHEpsilon S Y h t ≠ 0 ∧ MHEpsilon S Y h t ≠ 1) :
    HammingError S Y (MHEnsemble S Y h T) ≤
        Real.exp (-2 * ∑ t ∈ Finset.range T, (1 / 2 - MHEpsilon S Y h t) ^ 2) ∧
      (∀ γ : ℝ, 0 ≤ γ → (∀ t < T, γ ≤ 1 / 2 - MHEpsilon S Y h t) →
        HammingError S Y (MHEnsemble S Y h T) ≤ Real.exp (-2 * γ ^ 2 * T)) := by sorry

end FoundationsML.MultiClass
