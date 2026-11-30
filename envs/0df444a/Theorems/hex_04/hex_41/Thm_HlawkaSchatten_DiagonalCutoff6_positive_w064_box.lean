-- Prove2me | Theorems.hex_04.hex_41.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w064_box
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w064_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:59:03.405543+00:00
-- url     : https://prove2.me/theorems/0441bff6-773a-4098-8bc7-5b1c995cb29e
-- title:
--   Diagonal Hlawka coordinate box on [127/16, 8]
-- statement:
--   Let $p\in[127/16,8]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=315743/100000$, $A=142173/100000$, and $d=87073/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(18399/100000)M_i$ for $h\ne i$. Then
--   $$-76049/100000\le X_{ii}\le-30109/50000,\qquad 5233/6250\le X_{ji}\le 98951/100000\quad(j\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w064_box (p : ℝ) (hpa : (127/16 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (315743/100000 : ℝ) (142173/100000 : ℝ) (87073/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (18399/100000 : ℝ)*pair X i i) :
    ∀ j i, if j=i then -(76049/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(30109/50000 : ℝ) else (5233/6250 : ℝ) ≤ X j i ∧ X j i ≤ (98951/100000 : ℝ) := by sorry
