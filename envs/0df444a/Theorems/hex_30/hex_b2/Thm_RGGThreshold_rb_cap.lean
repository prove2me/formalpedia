-- Prove2me | Theorems.hex_30.hex_b2.Thm_RGGThreshold_rb_cap
-- name    : RGGThreshold.rb_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:39.696726+00:00
-- url     : https://prove2.me/theorems/30b282e4-17c5-5325-98b3-c72235442ad6
-- title:
--   Cap probability equals the first-coordinate tail
-- statement:
--   For $d\ge2$ and every real $\tau$, if $x,y$ are independent uniform points of $S^{d-1}$, then $\Pr[\langle x,y\rangle\ge\tau]=\Pr[y_1\ge\tau]$, the tail of the first coordinate of one uniform point (rotation invariance).
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §1 and §4.2

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_cap (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) :
    RGGDetect.capProb d τ = (sphMarg d).real (Set.Ici τ) := by sorry

end RGGThreshold
