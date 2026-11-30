-- Prove2me | Theorems.hex_3b.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1020_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1020_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:10:30.113665+00:00
-- url     : https://prove2.me/theorems/3b6f5f40-627a-4a64-a92a-b0f149d91828
-- title:
--   Hlawka positive-tail refinement 4 near exponent four
-- statement:
--   Let $p\in[2053/512,8213/2048]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=147099001/100000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(8489/100000)M_i$ and $(2111/12500)M_i$. Then every pair tail lies between $(10241/100000)M_i$ and $(14973/100000)M_i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1020_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2053/512 : ℝ) ≤ p) (hpb : p ≤ (8213/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147099001/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2111/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8489/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10241/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14973/100000 : ℝ)*pair X i i := by sorry
