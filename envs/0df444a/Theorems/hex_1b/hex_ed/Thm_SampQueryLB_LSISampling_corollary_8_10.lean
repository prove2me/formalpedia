-- Prove2me | Theorems.hex_1b.hex_ed.Thm_SampQueryLB_LSISampling_corollary_8_10
-- name    : SampQueryLB.LSISampling.corollary_8_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:23.627172+00:00
-- url     : https://prove2.me/theorems/1bed3e0e-ecce-5854-8e2e-5032a30659dc
-- title:
--   Corollary 8.10 — cap separation: $\mathbb E_U\mathrm{TV}(\rho_U,\pi_U)\ge\mathbb E_U[\pi_U(T_U)-\rho_U(T_U)]>0.55-(1.002\,q+1)\,p_d(t)$
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   Let $T_u=\{|s_u|\ge t\}$ (Definition 8.7) and let $U$ be uniform on $S^{d-1}$.
--
--   **Corollary 8.10 (Cap separation).** Let a randomized algorithm make at most $q$ queries, and let $\rho_u$ be the law of its output on $V_u$. Then
--   $$\mathbb E_U\,\mathrm{TV}(\rho_U,\pi_U)\ \ge\ \mathbb E_U\big[\pi_U(T_U)-\rho_U(T_U)\big]\ >\ 0.55-(1.002\,q+1)\,p_d(t).\tag{88}$$
--
--   This combines Propositions 8.8 and 8.9 through the inequality $\mathrm{TV}(\rho,\pi)\ge\pi(T)-\rho(T)$: an algorithm with few queries cannot be accurate on average over the hidden direction.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. The algorithm is a `WarmAlgorithm d` of the published model run with an initial sample $X_{\mathrm{init}}\sim\nu_0$, where $\nu_0$ is an arbitrary probability measure on $\mathbb R^d$, the same for every $u$, independent of the seed $\omega\sim\mathrm{Unif}[0,1]$. The source's randomized (seed-only) algorithm is the case in which the maps ignore $X_{\mathrm{init}}$; the generalization is the form needed for the warm-start reading of Theorem 9, and the source's argument applies unchanged because $X_{\mathrm{init}}$ is independent of the hidden direction. The statement is the conjunction of the strict inequality $0.55-(1.002q+1)p_d(t)<\int\big(\pi_u(T_u)-\rho_u(T_u)\big)\omega_d(du)$, a Bochner integral over the uniform law $\omega_d$, and of $\int\big(\pi_u(T_u)-\rho_u(T_u)\big)\omega_d(du)\le\int\mathrm{TV}(\rho_u,\pi_u)\,\omega_d(du)$, where the right side is a lower Lebesgue integral of the nonnegative function $u\mapsto\mathrm{TV}(\rho_u,\pi_u)$ and $\mathrm{TV}$ is the supremum over measurable sets. $p_d(a)$ is written with its direction, $\gamma_0(|s_{u}|\ge a)$; it does not depend on the unit vector (Lemma 8.5).
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 72, Corollary 8.10, display (88) (PDF p. 75)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem corollary_8_10 (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ (A : WarmAlgorithm d) (ν₀ : Measure (Point d)), IsProbabilityMeasure ν₀ → ∀ q : ℕ,
        (∀ u : Point d, ‖u‖ = 1 →
          ∀ᵐ p ∂(ν₀.prod seedLaw), A.numQueries (capV ϱ χ d t u) p.1 p.2 ≤ (q : ℕ∞)) →
        ∀ u₀ : Point d, ‖u₀‖ = 1 →
          0.55 - (1.002 * q + 1) * capTail d u₀ t <
            ∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
              (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
              ∂sphereUnif d ∧
          ENNReal.ofReal (∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
              (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
              ∂sphereUnif d) ≤
            ∫⁻ u, ENNReal.ofReal (tvDist (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀)
              (capPi ϱ χ d t (u : Point d))) ∂sphereUnif d := by sorry

end SampQueryLB.LSISampling
