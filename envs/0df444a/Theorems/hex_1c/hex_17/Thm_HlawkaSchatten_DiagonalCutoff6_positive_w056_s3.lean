-- Prove2me | Theorems.hex_1c.hex_17.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w056_s3
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w056_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:56:33.553793+00:00
-- url     : https://prove2.me/theorems/1c17ed10-362b-4a31-b590-97b4efee1fa9
-- title:
--   Symmetric Hlawka tail refinement 4 on [119/16, 15/2]
-- statement:
--   Let $p\in[119/16,15/2]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=293511/100000$, $A=5769/4000$, and $d=43133/50000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(19127/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(19127/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w056_s3 (p : ℝ) (hpa : (119/16 : ℝ) ≤ p) (hpb : p ≤ (15/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (293511/100000 : ℝ) (5769/4000 : ℝ) (43133/50000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (19127/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (19127/100000 : ℝ)*pair X i i := by sorry
