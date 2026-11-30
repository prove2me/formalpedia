-- Prove2me | Theorems.hex_19.hex_ac.Thm_Auto_aux_rv_complexEndpointEnergy_complexification_schwartz_endpoint
-- name    : Auto.aux_rv_complexEndpointEnergy_complexification_schwartz_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:56.105971+00:00
-- url     : https://prove2.me/theorems/19acc928-27bd-54e9-8d92-ae476f214702
-- title:
--   Auto: aux rv complex Endpoint Energy complexification schwartz endpoint
-- statement:
--   Complexifying a real Schwartz endpoint bound costs exactly `2^(2n)` in the
--   squared jump energy.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4591-L4605
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4591-L4605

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

theorem Auto.aux_rv_complexEndpointEnergy_complexification_schwartz_endpoint
    {n J : ℕ} (hn : 2 ≤ n) (t : Fin (J + 1) → ℝ) (htpos : ∀ j, 0 < t j)
    (π : Equiv.Perm (Fin n)) (f : Fin n → SchwartzMap (rteRealVector n) ℂ)
    (hreal : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (g i) (mainEndpointExponent n (π i)) volume ^ 2) :
    complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
      ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 := by sorry
