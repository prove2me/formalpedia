-- Prove2me | Theorems.hex_34.hex_f9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304061_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304061_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:35:02.47111+00:00
-- url     : https://prove2.me/theorems/34f9ac6e-9741-467b-ae9b-961aa8573d14
-- title:
--   Hlawka collision chart 304062, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304061_s1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((9839/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9839/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4823/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4823/5000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48273/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(48273/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((23877/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(23877/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5841/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5841/6250 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(93059/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(93059/100000 : ℝ)*X 1 2) := by sorry
