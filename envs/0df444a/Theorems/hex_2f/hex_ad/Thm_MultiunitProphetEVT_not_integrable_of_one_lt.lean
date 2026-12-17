-- Prove2me | Theorems.hex_2f.hex_ad.Thm_MultiunitProphetEVT_not_integrable_of_one_lt
-- name    : MultiunitProphetEVT.not_integrable_of_one_lt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:34:13.274877+00:00
-- url     : https://prove2.me/theorems/2fad1051-9ff3-5985-8068-4274de596694
-- title:
--   Index $\gamma>1$ forces an infinite mean
-- statement:
--   Let $F$ be a distribution on $[0,\infty)$ in the max-domain of attraction $D_\gamma$ with $\gamma>1$. Then $F$ has infinite mean:
--
--   $$E[X]=\int_0^\infty \bar F(x)\,dx=\infty .$$
--
--   In the Fréchet domain the tail $\bar F$ is regularly varying with index $-1/\gamma>-1$, so it is not integrable at infinity. The paper records this as "the case $\gamma\ge1$ occurs only when $E[X]=\infty$" (which is correct for $\gamma>1$; at $\gamma=1$ finite means are possible). It removes $\gamma>1$ from the finite-mean statements of Theorems 3.1 and 4.1.
--
--   **Formalization Note.** The conclusion is that the identity is not $\mu$-integrable.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Section 2, p. 5 (PDF 5): 'The case γ ≥ 1 occurs only when E[X] = ∞' (valid for γ > 1); de Haan and Ferreira (2006), Theorem 1.2.1(1) and Corollary 1.2.10.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem not_integrable_of_one_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : 1 < γ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ¬ Integrable (fun x : ℝ => x) μ := by sorry

end MultiunitProphetEVT
