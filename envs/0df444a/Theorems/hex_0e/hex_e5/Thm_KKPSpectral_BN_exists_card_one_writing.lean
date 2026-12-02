-- Prove2me | Theorems.hex_0e.hex_e5.Thm_KKPSpectral_BN_exists_card_one_writing
-- name    : KKPSpectral.BN.exists_card_one_writing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:45.013945+00:00
-- url     : https://prove2.me/theorems/0ee5988e-e5f8-5389-b158-20e054af100f
-- title:
--   BN: exists card one writing
-- statement:
--   The BN construction uses the exists card one writing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L390-L410
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L390-L410

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem KKPSpectral.BN.exists_card_one_writing (hn : Fintype.card n = 1) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) :
    ∃ (u : n → ℝ) (α : ℝ),
      0 ≤ α ∧ u ⬝ᵥ u = 1 ∧ X = α • vecMulVec u u := by sorry

alias «BN».«exists_card_one_writing» := KKPSpectral.BN.exists_card_one_writing
