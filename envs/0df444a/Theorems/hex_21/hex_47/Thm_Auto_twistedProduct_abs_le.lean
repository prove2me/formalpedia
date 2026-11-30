-- Prove2me | Theorems.hex_21.hex_47.Thm_Auto_twistedProduct_abs_le
-- name    : Auto.twistedProduct_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:31.682411+00:00
-- url     : https://prove2.me/theorems/2147ee42-ea91-46c5-a236-3ba2db093912
-- title:
--   Auto: twisted Product abs le
-- statement:
--   The Auto construction uses the twisted Product abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1282-L1293
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1282-L1293

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.twistedProduct_abs_le (n : ℕ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    |∏ i, f i (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ)) )| ≤
      ∏ i, SchwartzMap.seminorm ℝ 0 0 (f i) := by sorry
