-- Prove2me | Theorems.hex_12.hex_a9.Thm_Auto_aux_whitneyM3_fourierPlane_formula
-- name    : Auto.aux_whitneyM3_fourierPlane_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:38.381704+00:00
-- url     : https://prove2.me/theorems/12a96b44-9765-4959-989e-b9e24345a722
-- title:
--   Auto: aux whitney M3 fourier Plane formula
-- statement:
--   The Auto construction uses the aux whitney M3 fourier Plane formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4227-L4253
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4227-L4253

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

theorem Auto.aux_whitneyM3_fourierPlane_formula
    (K : RealPlane → ℝ) (p f : ℝ → ℝ)
    (hK : MemW0 K) (hp : MemW0 p) (hf : MemW0 f)
    (xi eta : ℝ) :
    aux_fourierPlane
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) (xi, eta) =
      aux_fourierPlane K (xi, eta) -
        (2 * (aux_fourierReal f xi * aux_fourierReal f eta) -
          aux_fourierReal p xi * aux_fourierReal p eta) := by sorry
