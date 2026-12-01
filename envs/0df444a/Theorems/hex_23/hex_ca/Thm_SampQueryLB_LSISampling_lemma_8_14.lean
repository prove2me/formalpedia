-- Prove2me | Theorems.hex_23.hex_ca.Thm_SampQueryLB_LSISampling_lemma_8_14
-- name    : SampQueryLB.LSISampling.lemma_8_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:43:54.963586+00:00
-- url     : https://prove2.me/theorems/23caf5f4-d26a-5191-adbb-cbd7cc6cd4db
-- title:
--   Lemma 8.14 — angular LSI: $\mu_{r,\beta}$ satisfies $\mathrm{LSI}\big(\frac{cd}{r^2R_t}\big)$ on the sphere of radius $r$, and $\mathrm{LSI}\big(\frac{cd}{r^2}\big)$ for $\beta=0$
-- statement:
--   Fix $\eta=10^{-3}$ and a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$; for $t\ge4$ let $h_t$ be the capped hinge of Definition 8.1. Let $\omega_d$ be the uniform probability measure on $S^{d-1}$, $u\in S^{d-1}$, and $s_u(\theta)=\sqrt d\,u\cdot\theta$. For $\beta\in[0,1]$ the angular law of strength $\beta$ is the probability law $\sigma_\beta(d\theta)\propto e^{\beta h_t(s_u(\theta))}\omega_d(d\theta)$, and for $r>0$, $\mu_{r,\beta}$ is the law of $r\Theta$ when $\Theta\sim\sigma_\beta$. Let $\gamma_0=N(0,\frac23I_d)$, $p_d(t)=\gamma_0(|s_u|\ge t)$ and $R_t=\frac1{p_d(t)t^2}$. Throughout §8, $t\ge4$ and $d\ge Dt^4$.
--
--   **Lemma 8.14 (Angular LSI).** For every $r>0$ and $\beta\in[0,1]$, the law $\mu_{r,\beta}$ satisfies
--   $$\mathrm{LSI}\Big(\frac{c\,d}{r^2R_t}\Big)$$
--   for the intrinsic gradient on the sphere of radius $r$. For $\beta=0$, it satisfies the sharper $\mathrm{LSI}\big(\frac{c\,d}{r^2}\big)$.
--
--   Conditionally on $\|x\|=r$, the direction of a sample of $\pi_u$ follows $\sigma_\beta$ with $\beta=\chi(r/\sqrt d)$; this estimate, uniform in $\beta$, is the angular input of the local log-Sobolev inequality (Lemma 8.12), and its rate is where the resistance $R_t$ of the caps enters.
--
--   **Formalization Note.** There is $D>0$ and a universal $c>0$, chosen after $\varrho$, such that both claims hold with this $c$ for all $t\ge4$, $d\ge Dt^4$, unit $u$, $r>0$. $\mathrm{LSI}(\alpha)$ on the sphere is $\mathrm{Ent}_\mu(f^2)\le\frac2\alpha\int\|\nabla_Sf\|^2d\mu$ for every restriction $f$ of a function in $C^\infty(\mathbb R^d)$, with $\nabla_Sf$ the tangential part of the Euclidean gradient. $p_d(a)$ is written with its direction, $\gamma_0(|s_{u}|\ge a)$; it does not depend on the unit vector (Lemma 8.5).
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 74 and p. 77, Lemma 8.14 (PDF p. 77, 80); proof §8.3.3, p. 78–80

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Definitions.hex_b3.hex_80.Def_SampQueryLB_LSISampling_AngularLaw

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem lemma_8_14 (ϱ : ℝ → ℝ) (hϱ : IsMollifier ϱ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 → ∀ r : ℝ, 0 < r →
        (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          SatisfiesLSISphere (scaledAngLaw ϱ d t β r u) (c * d / (r ^ 2 * resistance d u t))) ∧
        SatisfiesLSISphere (scaledAngLaw ϱ d t 0 r u) (c * d / r ^ 2) := by sorry

end SampQueryLB.LSISampling
