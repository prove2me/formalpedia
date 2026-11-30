-- Prove2me | Theorems.hex_21.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w001_s2
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w001_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:06:57.900467+00:00
-- url     : https://prove2.me/theorems/213ee5ae-d08a-4305-b0e3-25d8e100355f
-- title:
--   Symmetric Hlawka tail refinement 3 on [385/64, 193/32]
-- statement:
--   Let $p\in[385/64,193/32]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=46227/20000$, $A=30513/20000$, and $d=41653/50000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(25431/100000)M_i$ for $h\ne i$. Then\n$$|(V_i)_h|\le(4451/25000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w001_s2 (p : ℝ) (hpa : (385/64 : ℝ) ≤ p) (hpb : p ≤ (193/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (46227/20000 : ℝ) (30513/20000 : ℝ) (41653/50000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (25431/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (4451/25000 : ℝ)*pair X i i := by sorry
