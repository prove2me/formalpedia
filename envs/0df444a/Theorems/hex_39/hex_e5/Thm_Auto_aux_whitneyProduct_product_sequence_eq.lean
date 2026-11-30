-- Prove2me | Theorems.hex_39.hex_e5.Thm_Auto_aux_whitneyProduct_product_sequence_eq
-- name    : Auto.aux_whitneyProduct_product_sequence_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:42.9768+00:00
-- url     : https://prove2.me/theorems/39e5445a-9c0d-5662-bb0b-e3331624192c
-- title:
--   Auto: aux whitney Product product sequence eq
-- statement:
--   The Auto construction uses the aux whitney Product product sequence eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6524-L6544
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6524-L6544

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitneyProduct_product_sequence_eq (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1)
    (hpsi : psi ≠ 0) (a : ℤ → ℝ) :
    aux_whitneyProductSequence psi a =
      fun j y => (2 : ℝ) ^ 12 *
        aux_whitneySequence
          (aux_whitneyProduct_productData psi hsupport hderiv hpsi).kernel a j y := by sorry
