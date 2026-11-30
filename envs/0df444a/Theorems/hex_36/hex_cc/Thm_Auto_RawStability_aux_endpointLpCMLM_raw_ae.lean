-- Prove2me | Theorems.hex_36.hex_cc.Thm_Auto_RawStability_aux_endpointLpCMLM_raw_ae
-- name    : Auto.RawStability.aux_endpointLpCMLM_raw_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:08.265035+00:00
-- url     : https://prove2.me/theorems/36ccd333-a669-555a-bcd3-00b70155ecdf
-- title:
--   Raw Stability: aux endpoint Lp CMLM raw ae
-- statement:
--   The packed endpoint operator is represented almost everywhere by the
--   literal successive differences of the scaled twisted averages.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3914-L3938
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3914-L3938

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
open Auto.RawStability

theorem Auto.RawStability.aux_endpointLpCMLM_raw_ae
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (m : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n))) :
    ((aux_endpointLpCMLM p hp_top hsum t htpos m :
      Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
      fun z ↦ complexTwistedAverageAtScale (t z.1.succ) unitIntervalKernel
        (fun i x ↦ m i x) z.2 -
        complexTwistedAverageAtScale (t z.1.castSucc) unitIntervalKernel
          (fun i x ↦ m i x) z.2 := by sorry
