-- Prove2me | Theorems.hex_04.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w051_box
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w051_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:54:36.163042+00:00
-- url     : https://prove2.me/theorems/04ffd459-0403-403b-977f-803469772b4c
-- title:
--   Diagonal Hlawka coordinate box on [229/32, 115/16]
-- statement:
--   Let $p\in[229/32,115/16]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=56213/20000$, $A=14553/10000$, and $d=85767/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(551/3125)M_i$ for $h\ne i$. Then
--   $$-72887/100000\le X_{ii}\le-7573/12500,\qquad 84107/100000\le X_{ji}\le 24071/25000\quad(j\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w051_box (p : ℝ) (hpa : (229/32 : ℝ) ≤ p) (hpb : p ≤ (115/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (56213/20000 : ℝ) (14553/10000 : ℝ) (85767/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (551/3125 : ℝ)*pair X i i) :
    ∀ j i, if j=i then -(72887/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(7573/12500 : ℝ) else (84107/100000 : ℝ) ≤ X j i ∧ X j i ≤ (24071/25000 : ℝ) := by sorry
