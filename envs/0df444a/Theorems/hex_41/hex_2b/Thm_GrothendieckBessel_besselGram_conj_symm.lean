-- Prove2me | Theorems.hex_41.hex_2b.Thm_GrothendieckBessel_besselGram_conj_symm
-- name    : GrothendieckBessel.besselGram_conj_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:50:40.156135+00:00
-- url     : https://prove2.me/theorems/412b58e1-8eb7-5fb8-bd15-8064b8c96032
-- title:
--   Grothendieck Bessel: bessel Gram conj symm
-- statement:
--   Conjugate symmetry of the abstract Gram kernel.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/AbstractBessel.lean#L22-L27
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/AbstractBessel.lean#L22-L27

import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate
open GrothendieckBessel
universe u

theorem GrothendieckBessel.besselGram_conj_symm
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) :
  ∀ j k, besselGram x k j = star (besselGram x j k) := by sorry
