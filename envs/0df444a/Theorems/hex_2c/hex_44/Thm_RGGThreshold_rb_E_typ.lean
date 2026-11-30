-- Prove2me | Theorems.hex_2c.hex_44.Thm_RGGThreshold_rb_E_typ
-- name    : RGGThreshold.rb_E_typ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:54.177143+00:00
-- url     : https://prove2.me/theorems/2c449981-ae34-4e08-b546-dd8d53b94875
-- title:
--   $G(n,d,p)$ is weakly pseudorandom whp
-- statement:
--   There is an absolute $K>0$ such that for every $\eta>0$, for all large $n$, all $p\in[n^{-1/5},1/3]$, all $d\ge n^{12/5}$ and $\tau$ with $\Pr[\langle x_1,x_2\rangle\ge\tau]=p$,
--
--   $$\Pr\big[G(n,d,\tau)\notin\mathcal E_w(K)\big]\le\eta,$$
--
--   where $\mathcal E_w(K)$ consists of conditions (i), (ii), (iv) of Definition 2.2 (the spectral condition (iii) is not required).
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 2.3, p.9 and §A.2

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_E_typ : ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, (n : ℝ) ^ (12 / 5 : ℝ) ≤ d → ∀ τ : ℝ, RGGDetect.capProb d τ = p →
    (RGGDetect.prior n d).real {x | ¬ InEw K n p (RGGDetect.rggGraph τ x)} ≤ η := by sorry

end RGGThreshold
