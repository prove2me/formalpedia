-- Prove2me | Theorems.hex_47.hex_a2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c309063_s5
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c309063_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:42:51.908981+00:00
-- url     : https://prove2.me/theorems/47a20575-c866-49be-9c99-b24ed9d2431d
-- title:
--   Hlawka collision chart 309064, bounded proof step 6
-- statement:
--   For the normalized ordered chart on $[69/16,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c309063_s5 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev4 : (0 : ℝ) ≤ ((1259/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1259/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40899/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(40899/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9759/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(9759/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((30989/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(30989/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(15673/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(15673/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(29993/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(29993/100000 : ℝ)*X 1 2) := by sorry
