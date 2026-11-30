-- Prove2me | Theorems.hex_2d.hex_85.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1010_box
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1010_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:58:56.933603+00:00
-- url     : https://prove2.me/theorems/2d85b3d8-dcd7-4ac0-af6a-28a53d64d42c
-- title:
--   Hlawka positive-tail coordinate box near exponent four
-- statement:
--   Let $p\in[4101/1024,8203/2048]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=4590777/3125000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(11173/100000)M_i$ and $(6983/50000)M_i$. Then $-62223/100000\le X_{ii}\le-74/125$ and $39697/50000\le X_{ji}\le82823/100000$ for $j\ne i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1010_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4101/1024 : ℝ) ≤ p) (hpb : p ≤ (8203/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (4590777/3125000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6983/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11173/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(74/125 : ℝ) else (39697/50000 : ℝ) ≤ X j i ∧ X j i ≤ (82823/100000 : ℝ) := by sorry
