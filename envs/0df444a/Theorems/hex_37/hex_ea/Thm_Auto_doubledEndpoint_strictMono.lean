-- Prove2me | Theorems.hex_37.hex_ea.Thm_Auto_doubledEndpoint_strictMono
-- name    : Auto.doubledEndpoint_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:44.131427+00:00
-- url     : https://prove2.me/theorems/37eafd5f-1876-5ba8-bad9-0badcdd8ea7b
-- title:
--   Auto: doubled Endpoint strict Mono
-- statement:
--   The Auto construction uses the doubled Endpoint strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L497-L530
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L497-L530

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.doubledEndpoint_strictMono {J k : ℕ} (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (e : Fin k → Fin J)
    (hgap : ∀ i j, i < j → (e i).val + 1 < (e j).val) :
    StrictMono (doubledEndpoint N e) := by sorry
