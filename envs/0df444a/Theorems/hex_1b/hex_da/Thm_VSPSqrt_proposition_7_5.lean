-- Prove2me | Theorems.hex_1b.hex_da.Thm_VSPSqrt_proposition_7_5
-- name    : VSPSqrt.proposition_7_5
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:44:37.431463+00:00
-- url     : https://prove2.me/theorems/1bda11fb-05b3-578d-b66c-2748215b165e
-- title:
--   Proposition 7.5 — mixed moments
-- statement:
--   There is a constant $B>0$, depending only on $B_1=5$, with the following property. Let $\varphi$ be a bulk density on $\mathbb R^N$ with $\varphi\le e^\sigma$, $\sigma\ge0$, and $\varphi\gamma_N$ of class $\mathrm{SG}(B_1)$. Let $L:\mathbb C^D\to\mathbb C^N$ be complex-linear with $\lambda=\|L\|$. For all integers $m,c\ge0$ with $j=m+c\ge1$ and all $q\ge1$,
--   $$\|U^L_{m,c}(\varphi)\|_{L^q(G,g)}\le\lambda^c(Bj)^j\bigl(\sigma+12j^2+jq+j\bigr)^{m+c/2}.$$
--   Here $U^L_{m,c}(\varphi)=\langle M_{2m+c}(\varphi),\mathcal J_m\mathrm{He}^{\rm GOE}_m(G)\otimes L^{\otimes c}\mathrm{He}_c(g)\rangle$, with $G\sim\mathrm{GOE}(N)$ and $g\sim\gamma_D$ independent.
--
--   This is the bulk estimate used in Lemma 4.3.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 7, Proposition 7.5, p. 23

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem proposition_7_5 :
    ∃ B : ℝ, 0 < B ∧ ∀ (N D : ℕ) (φ : Vec N → ℝ) (σ : ℝ), 0 ≤ σ → IsBulkDensity N φ σ →
      ∀ (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ), 1 ≤ m + c →
      ∀ q : ℝ, 1 ≤ q →
        eLpNorm (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) (ENNReal.ofReal q)
            ((goe N).prod (gaussVec D)) ≤
          ENNReal.ofReal (‖L‖ ^ c * (B * (m + c : ℕ)) ^ (m + c) *
            (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ)) ^
              ((m : ℝ) + (c : ℝ) / 2)) := by sorry
end VSPSqrt
