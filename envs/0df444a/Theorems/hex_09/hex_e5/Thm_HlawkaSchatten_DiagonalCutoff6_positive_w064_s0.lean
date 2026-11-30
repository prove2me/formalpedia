-- Prove2me | Theorems.hex_09.hex_e5.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w064_s0
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w064_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:59:06.63202+00:00
-- url     : https://prove2.me/theorems/09e52181-86ee-4647-830c-69cbb5a9f2cf
-- title:
--   Symmetric Hlawka tail refinement 1 on [127/16, 8]
-- statement:
--   Let $p\in[127/16,8]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=315743/100000$, $A=142173/100000$, and $d=87073/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(1)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(20487/50000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w064_s0 (p : ℝ) (hpa : (127/16 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (315743/100000 : ℝ) (142173/100000 : ℝ) (87073/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (20487/50000 : ℝ)*pair X i i := by sorry
