-- Prove2me | Theorems.hex_3a.hex_27.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308045_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308045_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:21:25.035005+00:00
-- url     : https://prove2.me/theorems/3a27ff61-5900-43cc-94d3-a025c4f8eba3
-- title:
--   Hlawka collision chart 308046, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[17/4,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308045_s1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((84521/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(84521/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-10309/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-10309/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(92827/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(92827/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((12563/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(12563/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-13477/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-13477/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(15947/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(15947/20000 : ℝ)*X 1 2) := by sorry
