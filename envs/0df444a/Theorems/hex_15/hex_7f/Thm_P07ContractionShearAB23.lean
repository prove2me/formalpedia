-- Prove2me | Theorems.hex_15.hex_7f.Thm_P07ContractionShearAB23
-- name    : P07ContractionShearAB23
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T17:14:32.544515+00:00
-- url     : https://prove2.me/theorems/157fd232-45c3-57fd-a95f-6a8370fd5b0d
-- title:
--   Contraction commutes with the P07 elementary shears in anchor coordinates 2 and 3
-- statement:
--   Let $A=\{0,1,2,3\}$ and let $g$ be a coefficient function over $\mathbb F_2$ on subsets of eight variables. For an elementary shear with $a\in\{2,3\}$, $b\notin A$ and $c\in\mathbb F_2$, coefficient contraction intertwines the induced four-form, vector and support-coordinate shears. The equality holds on every support, hence in particular on cubic supports. This is a component of the normalization-invariance proof, not the full rank-spectrum result.
-- source:
--   Explicit formalization of the P07 shear-normalization step; background https://prove2.me/theorems/d47ba496-5344-5e77-8941-2cce36cea1c5

import Definitions.hex_a2.hex_fd.Def_P07ContractionShear

theorem P07ContractionShearAB23 (g : P07FourForm.Normalize.Support → ZMod 2) (x : Fin 8 → ZMod 2)
    (s : P07FourForm.Normalize.Support) (a b : Fin 8) (c : ZMod 2)
    (ha : a = 2 ∨ a = 3) (hb : b ∉ P07FourForm.Normalize.A) :
    P07FourForm.Normalize.contractionCoeffs (P07FourForm.Normalize.shear g a b c) x s =
      P07FourForm.Normalize.shear
        (P07FourForm.Normalize.contractionCoeffs g (P07FourForm.Normalize.vectorShear x a b c)) a b c s := by sorry
