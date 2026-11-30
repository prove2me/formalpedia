-- Prove2me | Theorems.hex_47.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w039_box
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w039_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:50:31.914786+00:00
-- url     : https://prove2.me/theorems/47cb0c16-73ba-4cbe-bc46-870af9fb5e82
-- title:
--   Diagonal Hlawka coordinate box on [217/32, 109/16]
-- statement:
--   Let $p\in[217/32,109/16]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=52909/20000$, $A=147489/100000$, and $d=42521/50000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(3627/20000)M_i$ for $h\ne i$. Then
--   $$-72419/100000\le X_{ii}\le-14871/25000,\qquad 83147/100000\le X_{ji}\le 12013/12500\quad(j\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w039_box (p : ℝ) (hpa : (217/32 : ℝ) ≤ p) (hpb : p ≤ (109/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (52909/20000 : ℝ) (147489/100000 : ℝ) (42521/50000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3627/20000 : ℝ)*pair X i i) :
    ∀ j i, if j=i then -(72419/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(14871/25000 : ℝ) else (83147/100000 : ℝ) ≤ X j i ∧ X j i ≤ (12013/12500 : ℝ) := by sorry
