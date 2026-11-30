-- Prove2me | Theorems.hex_0f.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w014_s1
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w014_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:41:40.161463+00:00
-- url     : https://prove2.me/theorems/0fd807fc-17ec-4658-9021-502d67f25807
-- title:
--   Symmetric Hlawka tail refinement 2 on [199/32, 399/64]
-- statement:
--   Let $p\in[199/32,399/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=14997/6250$, $A=151041/100000$, and $d=16761/20000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(53253/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(23313/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w014_s1 (p : ℝ) (hpa : (199/32 : ℝ) ≤ p) (hpb : p ≤ (399/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14997/6250 : ℝ) (151041/100000 : ℝ) (16761/20000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (53253/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (23313/100000 : ℝ)*pair X i i := by sorry
