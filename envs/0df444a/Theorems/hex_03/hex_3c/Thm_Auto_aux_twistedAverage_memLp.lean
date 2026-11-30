-- Prove2me | Theorems.hex_03.hex_3c.Thm_Auto_aux_twistedAverage_memLp
-- name    : Auto.aux_twistedAverage_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:04:01.857932+00:00
-- url     : https://prove2.me/theorems/033c814b-c664-5b7b-aed5-292674fd1f15
-- title:
--   Auto: aux twisted Average mem Lp
-- statement:
--   A twisted average of a square-integrable scalar kernel against a Schwartz
--   tuple is square-integrable.  This public interface is used by the final
--   short/long-variation reduction.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L494-L498
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L494-L498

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

theorem Auto.aux_twistedAverage_memLp {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (chi : ℝ → ℝ) (hchi : MemLp chi 2 volume) :
    MemLp (twistedAverage chi (fun i x ↦ f i x)) 2 volume := by sorry
