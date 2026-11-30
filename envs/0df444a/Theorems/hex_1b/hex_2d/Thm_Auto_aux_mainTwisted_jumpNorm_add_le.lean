-- Prove2me | Theorems.hex_1b.hex_2d.Thm_Auto_aux_mainTwisted_jumpNorm_add_le
-- name    : Auto.aux_mainTwisted_jumpNorm_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:15:45.337343+00:00
-- url     : https://prove2.me/theorems/1b2d82ee-70e8-58d3-a4cb-b31079da24d4
-- title:
--   Auto: aux main Twisted jump Norm add le
-- statement:
--   The Auto construction uses the aux main Twisted jump Norm add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11829-L11836
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11829-L11836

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
open Filter Finset Topology

theorem Auto.aux_mainTwisted_jumpNorm_add_le {n J : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (t : aux_scaleChain J) (j : Fin J) (u v : ℝ → ℝ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    aux_mainTwisted_jumpNorm f t j (u + v) ≤
      aux_mainTwisted_jumpNorm f t j u + aux_mainTwisted_jumpNorm f t j v := by sorry
