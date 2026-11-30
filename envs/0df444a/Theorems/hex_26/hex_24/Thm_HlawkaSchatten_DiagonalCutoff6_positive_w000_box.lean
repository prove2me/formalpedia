-- Prove2me | Theorems.hex_26.hex_24.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w000_box
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w000_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:06:58.331145+00:00
-- url     : https://prove2.me/theorems/2624f13d-62af-4756-93b9-9c9fcacc6cbb
-- title:
--   Diagonal Hlawka coordinate box on [6, 385/64]
-- statement:
--   Let $p\in[6,385/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=115229/50000$, $A=152691/100000$, and $d=83267/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(1101/6250)M_i$ for $h\ne i$. Then\n$$-69527/100000\le X_{ii}\le-29573/50000,\qquad 82729/100000\le X_{ji}\le 46729/50000\quad(j\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w000_box (p : ℝ) (hpa : (6 : ℝ) ≤ p) (hpb : p ≤ (385/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (115229/50000 : ℝ) (152691/100000 : ℝ) (83267/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1101/6250 : ℝ)*pair X i i) :
    ∀ j i, if j=i then -(69527/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(29573/50000 : ℝ) else (82729/100000 : ℝ) ≤ X j i ∧ X j i ≤ (46729/50000 : ℝ) := by sorry
