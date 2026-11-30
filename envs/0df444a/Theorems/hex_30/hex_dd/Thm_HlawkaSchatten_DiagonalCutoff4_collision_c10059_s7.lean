-- Prove2me | Theorems.hex_30.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s7
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10059_s7
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:27:11.552979+00:00
-- url     : https://prove2.me/theorems/30dd9974-a6ca-4974-b4c8-ecf02aeb9fbc
-- title:
--   Hlawka collision chart 10060, bounded proof step 8
-- statement:
--   For the normalized ordered chart on $[4,129/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10059_s7 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]])
    (hprev6 : (0 : ℝ) ≤ ((78249/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(78249/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38361/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38361/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(53691/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(53691/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((63041/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(63041/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7547/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(7547/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(2801/10000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(2801/10000 : ℝ)*X 1 2) := by sorry
