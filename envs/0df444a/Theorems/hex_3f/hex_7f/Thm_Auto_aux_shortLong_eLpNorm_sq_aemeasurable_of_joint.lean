-- Prove2me | Theorems.hex_3f.hex_7f.Thm_Auto_aux_shortLong_eLpNorm_sq_aemeasurable_of_joint
-- name    : Auto.aux_shortLong_eLpNorm_sq_aemeasurable_of_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:49.425472+00:00
-- url     : https://prove2.me/theorems/3f7f6439-7f16-54bc-a422-00a96cc4503b
-- title:
--   Auto: aux short Long e Lp Norm sq aemeasurable of joint
-- statement:
--   The Auto construction uses the aux short Long e Lp Norm sq aemeasurable of joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1818-L1831
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1818-L1831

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

theorem Auto.aux_shortLong_eLpNorm_sq_aemeasurable_of_joint {n : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjoint : AEStronglyMeasurable (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦
      g tx.1 tx.2) (volume.prod volume)) :
    AEMeasurable (fun t ↦ eLpNorm (g t) 2 volume ^ (2 : ℝ)) volume := by sorry
