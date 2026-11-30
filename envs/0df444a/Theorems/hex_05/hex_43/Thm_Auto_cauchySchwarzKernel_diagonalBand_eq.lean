-- Prove2me | Theorems.hex_05.hex_43.Thm_Auto_cauchySchwarzKernel_diagonalBand_eq
-- name    : Auto.cauchySchwarzKernel_diagonalBand_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:13.110524+00:00
-- url     : https://prove2.me/theorems/05430136-8a0f-5685-82aa-73ebc400b407
-- title:
--   Auto: cauchy Schwarz Kernel diagonal Band eq
-- statement:
--   The Auto construction uses the cauchy Schwarz Kernel diagonal Band eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L592-L607
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L592-L607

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

theorem Auto.cauchySchwarzKernel_diagonalBand_eq {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) (J : ℕ) :
    (fun y => ∑ j ∈ Finset.range J, aux_diagonalBandSequence D h (j : ℤ) y) =
      cauchySchwarzKernel
        (fun l : Fin J => aux_liftPlaneKernel (reductionNKernel n D h (l.1 : ℤ)))
        (fun l : Fin J => reductionSigma D h (l.1 : ℤ)) (0 : Fin 1) := by sorry
