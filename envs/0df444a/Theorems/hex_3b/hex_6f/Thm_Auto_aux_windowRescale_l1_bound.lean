-- Prove2me | Theorems.hex_3b.hex_6f.Thm_Auto_aux_windowRescale_l1_bound
-- name    : Auto.aux_windowRescale_l1_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:38.315195+00:00
-- url     : https://prove2.me/theorems/3b6f2236-6cae-5bf6-b6d4-8fa994ddec09
-- title:
--   Auto: aux window Rescale l1 bound
-- statement:
--   The Auto construction uses the aux window Rescale l1 bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1840-L1844
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1840-L1844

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

theorem Auto.aux_windowRescale_l1_bound (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, ‖aux_windowRescale phi t x‖) ≤ 16 * C_uniPair := by sorry
