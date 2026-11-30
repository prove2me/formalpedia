-- Prove2me | Theorems.hex_44.hex_ef.Thm_Auto_aux_mainAuxTwo_chain_to_dyadicChain
-- name    : Auto.aux_mainAuxTwo_chain_to_dyadicChain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:52.022934+00:00
-- url     : https://prove2.me/theorems/44efb1c4-70e6-5591-b4c0-87b980c6289e
-- title:
--   Auto: aux main Aux Two chain to dyadic Chain
-- statement:
--   Pad a finite strictly increasing sequence by one terminal exponent.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3711-L3739
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3711-L3739

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_mainAuxTwo_chain_to_dyadicChain (J : ℕ) (hJ : 0 < J)
    (ks : {u : Fin J → ℤ // StrictMono u}) :
    ∃ q : aux_dyadicChain J, ∀ j : Fin J, q.1 j.castSucc = ks.1 j := by sorry
