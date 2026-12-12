-- Prove2me | Theorems.hex_45.hex_2d.Thm_syracuse_primitive_word_residual_after_square_root_distance
-- name    : syracuse_primitive_word_residual_after_square_root_distance
-- status  : Open
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:00:25.59832+00:00
-- url     : https://prove2.me/theorems/452dcd1c-158c-559b-95fc-34b75d427dc4
-- title:
--   Primitive Syracuse words after the run, clock and square-root distance bounds
-- statement:
--   Let $w$ be a primitive word of positive integers of length $p$ and sum $H$. Thus no rotation by $i$ with $0<i<p$ fixes $w$. Define
--   $$
--    C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^a C(v),
--    \qquad D=2^H-3^p,\qquad F=6{,}148{,}849{,}664.
--   $$
--   Write $h$ for the number of entries of $w$ that are at least two and $\Lambda=H\log 2-p\log 3$, using natural logarithms. Assume $D>0$ and $C(v)\ge FD$ for every rotation $v$ of $w$.
--
--   Suppose there are positive integers $a,b$ with
--   $$
--   p=111202a+79335b,\qquad H=176251a+125743b.
--   $$
--   Assume the bounds
--   $$
--    h\ge44,\qquad p\,3^h<5^h,\qquad F\Lambda<h,\qquad \Lambda<2/3.
--   $$
--   For each rotation $v$ let $d(v)$ count the indices $0\le i<p$ for which
--   $$
--    v_i\ne\left\lfloor\frac{(i+1)H}{p}\right\rfloor-
--             \left\lfloor\frac{iH}{p}\right\rfloor .
--   $$
--   Suppose also that $25d(v)^2>36p$ for every rotation. Prove
--   $$
--    D\nmid C(w).
--   $$
--   The hypotheses impose the necessary run, clock and distance bounds simultaneously. The remaining question is whether the corresponding rational affine cycle can have integer states.
-- source:
--   Original reduction of the two open Syracuse word problems https://prove2.me/theorems/7f367ea3-f244-526a-88f7-a9dfeab86ced and https://prove2.me/theorems/d257064e-70a7-5297-b4dc-f8fd2647784c. Statement syracuse_primitive_word_residual_after_square_root_distance (capacity/assemble_junction.py, lines 18–36, revision 47b8855ecaae023184ffe551c0ba2ee1ef56a050). Necessary conditions are https://prove2.me/theorems/833bb39c-ea6e-574d-8b36-f141512e0966, https://prove2.me/theorems/4fa91131-f073-5054-a02e-27e5708ef8b1 and https://prove2.me/theorems/de74a7fe-6547-505a-9a9d-5724c96c8559.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_residual_after_square_root_distance (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hruns : 44 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hperiod : w.length * 3^(w.filter (fun a => 2 ≤ a)).length <
      5^(w.filter (fun a => 2 ≤ a)).length)
    (hcharge : (6148849664 : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) <
      (w.filter (fun a => 2 ≤ a)).length)
    (hstrip : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
