-- Prove2me | Theorems.hex_0b.hex_83.Thm_OfflineStochMatch_Attenuation_side_int_one
-- name    : OfflineStochMatch.Attenuation.side_int_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:17:54.597163+00:00
-- url     : https://prove2.me/theorems/0b8364a0-8812-50e9-9a94-3f0b282c2697
-- title:
--   Integrated Poisson lower bound for the side probability at $x\in[0,1]$
-- statement:
--   Fix an edge $e$, an endpoint $r$ of $e$ with finite patience $t_r=n\ge2$, and let $E(r)$ be the edges other than $e$ incident to $r$. Let $p\in[0,1]^E$, $y\in[0,1]^E$, let $\tilde a$ be the exponential attenuation $e^{-z/2}$ or the linear attenuation $1-z/2$, and let $S(x)$ be the one-sided relaxed probability at $r$ (definition `sideProb`): every $f\in E(r)$ independently arrives before $e$ with probability $x$, is selected with probability $y_f$, survives attenuation with probability $\tilde a(p_fy_f)$ and succeeds with probability $p_f$; $S(x)$ is the probability that no edge of $E(r)$ succeeds and fewer than $n$ of them fail.
--
--   Let $K\in[0,1]$ and $L\in[0,n-1]$ be budgets with
--
--   $$\sum_{f\in E(r)}p_fy_f\le K,\qquad \sum_{f\in E(r)}y_f\le K+L .$$
--
--   Then
--
--   $$\int_0^1 e^{-xK}\,\Pr\big[\mathrm{Pois}(xL)<n\big]\,dx\;\le\;\int_0^1 S(x)\,dx,\qquad \Pr\big[\mathrm{Pois}(xL)<n\big]=\sum_{k=0}^{n-1}e^{-xL}\frac{(xL)^k}{k!}.$$
--
--   The left integrand is the Poisson limit of the side probability in which the success mass $K$ and the failure mass $L$ are spread over infinitely many infinitesimal edges without attenuation. With $K=Z(1-p_ey_e)$ and $L=Z(n-1)$, applied to the scaled vector $Zy$, this statement and the scaling inequality `sideProb_scale` give the cumulative bound $\int_0^Z e^{-x(1-p_ey_e)}\Pr[\mathrm{Pois}(x(n-1))<n]\,dx\le\int_0^Z S(x)\,dx$ of `side_majorization`, which replaces the paper's bound (9) and its Lemma 2 (the splitting step of Lemma 2 does not hold for fractional $p_f$).
--
--   **Formalization Note** The Poisson cdf is written as an explicit finite sum.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2 pp. 11-15 (one-sided relaxed condition at an endpoint r of e, the attenuated probing of the edges of E(r), and the bound (9) on its probability)

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation

theorem side_int_one {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (n : ℕ) (hn : 2 ≤ n) (htn : t r = n) (K L : ℝ) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hL0 : 0 ≤ L) (hL1 : L ≤ (n : ℝ) - 1)
    (hz : ∑ f ∈ otherIncident G e r, p f * y f ≤ K)
    (hY : ∑ f ∈ otherIncident G e r, y f ≤ K + L) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(x * K)) *
        ∑ k ∈ Finset.range n, Real.exp (-(x * L)) * (x * L) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..1, sideProb G p t y aT e r x := by sorry

end OfflineStochMatch.Attenuation
