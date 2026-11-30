-- Prove2me | Theorems.hex_37.hex_f7.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w004_s1
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w004_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:07:03.242222+00:00
-- url     : https://prove2.me/theorems/37f705b6-2cf5-4dda-8d72-d2d21a5af484
-- title:
--   Symmetric Hlawka tail refinement 2 on [97/16, 389/64]
-- statement:
--   Let $p\in[97/16,389/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=116583/50000$, $A=76101/50000$, and $d=2607/3125$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(54929/100000)M_i$ for $h\ne i$. Then\n$$|(V_i)_h|\le(24899/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w004_s1 (p : ℝ) (hpa : (97/16 : ℝ) ≤ p) (hpb : p ≤ (389/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (116583/50000 : ℝ) (76101/50000 : ℝ) (2607/3125 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (54929/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (24899/100000 : ℝ)*pair X i i := by sorry
