-- Prove2me | Theorems.hex_14.hex_31.Thm_Helfgott_etaTwo_second_case_decomposition_book
-- name    : Helfgott.etaTwo_second_case_decomposition_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T05:17:40.308323+00:00
-- url     : https://prove2.me/theorems/14312a9d-ca6e-5640-a7b6-b2582f93c164
-- title:
--   Vaughan decomposition of S_{η₂}: S = S_{I,1} - S_{I,2} + S_{II} + S_{0,∞} + S_{0,2}
-- statement:
--   Vaughan's identity for the weight $\eta_2$ [H, (3.11)], with $f=1_{\text{odd}}$: for $x>0$ and integers $U,V\ge0$, the minor-arc sum $S_{\eta_2}(\alpha,x)$ splits into the two Type I sums, the Type II sum, and the two zero parts,
--   $$S_{\eta_2}(\alpha,x)=S_{I,1}(\alpha,x)-S_{I,2}(\alpha,x)+S_{II}(\alpha,x)+S_{0,\infty}(\alpha,x,V)+S_{0,2}(\alpha,x).$$
--   This is the identity behind [H, (3.11)] that drives the whole second-choice estimate: it is where $\Lambda=\log*1$ is expanded by Vaughan's identity `vaughan U V` and each of the four resulting arithmetic functions is matched to a sum over $\mathbb{T}$.
-- source:
--   MinorArcs/Decomposition.lean (decomposition)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums

open Real
open Helfgott

namespace Helfgott

theorem etaTwo_second_case_decomposition_book (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ)
    (hx : 0 < x) :
    coordinatedExpSum etaTwo x α =
      typeILog α x (U : ℝ) - typeI2 α x (U : ℝ) (V : ℝ) + typeII α x U V +
        S0inf α x V + S0two α x := by sorry

end Helfgott
