-- Prove2me | Theorems.hex_23.hex_57.Thm_WangRenyiEntropy_Noninteger_hard_instance_tv
-- name    : WangRenyiEntropy.Noninteger.hard_instance_tv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:10:14.815197+00:00
-- url     : https://prove2.me/theorems/2357ea78-2997-4f81-ae35-47bf2eaf66df
-- title:
--   Condition (2) of Theorem 3.2: Poissonized count mixtures of the two priors are close
-- statement:
--   Condition (2) of the proof of Theorem 3.2, with an explicit bound.
--
--   Let $K\ge1$ and let $\nu_0,\nu_1$ be laws on $[0,K^2]$ whose moments of orders $1,\dots,K$ agree, with second moments at most $2$; write $\mu$ for their common mean. Let $s\ge1$, $m+s\le d$, $t>0$, $M\ge0$ with $1-mt\mu\ge4/5$ and $2eMtK<1$. For $b\in\{0,1\}$ let $Q_b$ be the law of the counts $X\in\mathbb N^d$ obtained by drawing $U_1,\dots,U_m$ iid from $\nu_b$ and then independent $X_i\sim\mathrm{Poi}(Mp_i(U))$, where $p(U)$ is the hard instance. Then
--   $$\sum_{c\in\mathbb N^d}|Q_0(c)-Q_1(c)|\le4\big(24mt^2+2\sqrt{Mmt^2}\big)+2m(2eMtK)^K .$$
--
--   The proof compares each $Q_b$ with the product of the $m$ one-dimensional Poisson mixtures and the Poisson laws with the mean remainder $1-mt\mu$ (Eqs. (15)-(18), using Chebyshev and a Hellinger/Pinsker bound for Poisson products), and bounds the distance between the two product laws coordinatewise by Lemma 2.3 (Eq. (19)).
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed pp. 11-12 (Condition (2), Eqs. (15)-(19))

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem hard_instance_tv (K : ℕ) (hK : 1 ≤ K) (ν₀ ν₁ : BoundedLaw ((K : ℝ) ^ 2))
    (hmatch : MomentMatching K ν₀ ν₁) (h2₀ : moment ν₀ 2 ≤ 2) (h2₁ : moment ν₁ 2 ≤ 2)
    (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (t M : ℝ) (ht : 0 < t) (hM : 0 ≤ M)
    (hER : 4 / 5 ≤ 1 - m * t * moment ν₀ 1)
    (hsmall : 2 * Real.exp 1 * M * t * K < 1) :
    ∑' c : Fin d → ℕ, ENNReal.ofReal |(hardCountMixture d m s t M (hardPrior m ν₀) c).toReal -
        (hardCountMixture d m s t M (hardPrior m ν₁) c).toReal| ≤
      ENNReal.ofReal (tvBound m K t M) := by sorry

end WangRenyiEntropy.Noninteger
