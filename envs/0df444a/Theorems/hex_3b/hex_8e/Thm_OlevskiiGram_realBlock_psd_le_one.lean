-- Prove2me | Theorems.hex_3b.hex_8e.Thm_OlevskiiGram_realBlock_psd_le_one
-- name    : OlevskiiGram.realBlock_psd_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:32:19.78418+00:00
-- url     : https://prove2.me/theorems/3b8ea482-0472-5965-86fe-f41bac45ad13
-- title:
--   Olevskii Gram: real Block psd le one
-- statement:
--   The real block matrix of a Hermitian complex matrix `0 ≤ G ≤ I` also satisfies
--   `0 ≤ G̃ ≤ I`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L131-L168
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L131-L168

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.realBlock_psd_le_one
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) :
    ComplexHermitian G → ComplexLoewnerBetweenZeroAndOne G →
      let Gtilde := realBlockMatrix (complexReMatrix G) (complexImMatrix G)
      RealSymmetric Gtilde ∧ RealLoewnerBetweenZeroAndOne Gtilde := by sorry
