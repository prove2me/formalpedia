-- Prove2me | Theorems.hex_01.hex_e2.Thm_SampQueryLB_LSISampling_lemma_8_6
-- name    : SampQueryLB.LSISampling.lemma_8_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:39.224154+00:00
-- url     : https://prove2.me/theorems/01e27509-0936-55ff-b8d3-175398ff38b8
-- title:
--   Lemma 8.6 — uniform normalizers $1\le Z_\beta\le3.1$, $1\le Z_u\le3.1$, and the common warm start $d\gamma_0/d\pi_u\le3.1$
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   Let $q_d$ be the density of the latitude under $\gamma_0$ (Lemma 8.5).
--
--   **Lemma 8.6 (Uniform normalizers and a common warm start).** For $\beta\in[0,1]$, define $Z_\beta:=\int_{\mathbb R}e^{\beta h_t(s)}q_d(s)\,ds$. Then
--   $$1\le Z_\beta\le3.1\quad\text{for every }\beta\in[0,1],\qquad 1\le Z_u\le3.1\quad\text{for every }u\in S^{d-1}.$$
--   Furthermore, $\dfrac{d\gamma_0}{d\pi_u}\le3.1$ everywhere.
--
--   The perturbation changes the normalizer by at most a constant factor, so the single Gaussian $\gamma_0$, which does not depend on $u$, is a warm start for every $\pi_u$ at once; after rescaling it is the common warm start $\nu$ of Theorem 9.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. The last claim is stated in three forms: $\gamma_0$ has density $Z_u\,e^{-\chi(\|x\|/\sqrt d)h_t(s_u(x))}$ with respect to $\pi_u$; this density is at most $3.1$ at every $x$; and $\gamma_0$ is $3.1$-warm with respect to $\pi_u$ in the sense of §2.2 ($\gamma_0\ll\pi_u$ and the Radon–Nikodym derivative is at most $3.1$ $\pi_u$-almost everywhere).
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 71, Lemma 8.6 (PDF p. 74)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem lemma_8_6 (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → 1 ≤ angZ ϱ d t β ∧ angZ ϱ d t β ≤ 3.1) ∧
      ∀ u : Point d, ‖u‖ = 1 →
        (1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ 3.1) ∧
        gamma0 d = (capPi ϱ χ d t u).withDensity
          (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))) ∧
        (∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) ∧
        IsWarm (gamma0 d) (capPi ϱ χ d t u) 3.1 := by sorry

end SampQueryLB.LSISampling
