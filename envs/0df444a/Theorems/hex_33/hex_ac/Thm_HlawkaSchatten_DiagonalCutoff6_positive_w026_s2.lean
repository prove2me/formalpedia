-- Prove2me | Theorems.hex_33.hex_ac.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w026_s2
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w026_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:46:39.362461+00:00
-- url     : https://prove2.me/theorems/33ac9c53-9046-4578-9ed4-5ff686abce41
-- title:
--   Symmetric Hlawka tail refinement 3 on [205/32, 411/64]
-- statement:
--   Let $p\in[205/32,411/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=124061/50000$, $A=149757/100000$, and $d=84239/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(21739/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(1717/10000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w026_s2 (p : ℝ) (hpa : (205/32 : ℝ) ≤ p) (hpb : p ≤ (411/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (124061/50000 : ℝ) (149757/100000 : ℝ) (84239/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (21739/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (1717/10000 : ℝ)*pair X i i := by sorry
