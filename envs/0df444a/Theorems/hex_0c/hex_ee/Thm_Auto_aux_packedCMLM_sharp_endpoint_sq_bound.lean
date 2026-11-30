-- Prove2me | Theorems.hex_0c.hex_ee.Thm_Auto_aux_packedCMLM_sharp_endpoint_sq_bound
-- name    : Auto.aux_packedCMLM_sharp_endpoint_sq_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:58.626293+00:00
-- url     : https://prove2.me/theorems/0cee47e7-d79e-5fd4-b68f-b7b0f95e465d
-- title:
--   Auto: aux packed CMLM sharp endpoint sq bound
-- statement:
--   A sharp endpoint estimate transfers from a packed CMLM's raw-energy equality on Schwartz
--   tuples to arbitrary endpoint `Lp` inputs.  It is applied to
--   `RawStability.aux_endpointLpCMLM` using its exact raw-energy theorem.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4684-L4714
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4684-L4714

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

theorem Auto.aux_packedCMLM_sharp_endpoint_sq_bound
    {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ j, 0 < t j)
    (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (π : Equiv.Perm (Fin n))
    (hp : p = fun i ↦ mainEndpointExponent n (π i))
    (B : ContinuousMultilinearMap ℂ
      (fun i ↦ Lp ℂ (p i) (volume : Measure (rteRealVector n)))
      (Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))))
    (hpacked : ∀ f : Fin n → SchwartzMap (rteRealVector n) ℂ,
      eLpNorm ((B (fun i ↦ (f i).toLp (p i) volume) :
        Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
          (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) 2
          ((Measure.count : Measure (Fin J)).prod volume) ^ 2 =
        complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x))
    (hreal : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (g i) (mainEndpointExponent n (π i)) volume ^ 2) :
    ∀ g : (i : Fin n) → Lp ℂ (p i) (volume : Measure (rteRealVector n)),
      ‖B g‖ ^ 2 ≤
        (C_interpolated_real_variable_estimate n * jumpGrowth n J) *
          ∏ i, ‖g i‖ ^ 2 := by sorry
