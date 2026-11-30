-- Prove2me | Theorems.hex_31.hex_bc.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w056_box
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w056_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:55:50.760852+00:00
-- url     : https://prove2.me/theorems/31bca8bb-fffd-4c46-89ab-fb761cb37475
-- title:
--   Diagonal Hlawka coordinate box on [119/16, 15/2]
-- statement:
--   Let $p\in[119/16,15/2]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=293511/100000$, $A=5769/4000$, and $d=43133/50000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(19127/100000)M_i$ for $h\ne i$. Then
--   $$-75551/100000\le X_{ii}\le-47/80,\qquad 41271/50000\le X_{ji}\le 24731/25000\quad(j\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w056_box (p : ℝ) (hpa : (119/16 : ℝ) ≤ p) (hpb : p ≤ (15/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (293511/100000 : ℝ) (5769/4000 : ℝ) (43133/50000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (19127/100000 : ℝ)*pair X i i) :
    ∀ j i, if j=i then -(75551/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(47/80 : ℝ) else (41271/50000 : ℝ) ≤ X j i ∧ X j i ≤ (24731/25000 : ℝ) := by sorry
