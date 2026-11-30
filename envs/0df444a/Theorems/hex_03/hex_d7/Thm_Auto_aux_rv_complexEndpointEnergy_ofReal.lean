-- Prove2me | Theorems.hex_03.hex_d7.Thm_Auto_aux_rv_complexEndpointEnergy_ofReal
-- name    : Auto.aux_rv_complexEndpointEnergy_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:45.324579+00:00
-- url     : https://prove2.me/theorems/03d7c243-bfcb-5a3a-b668-b798b55d1b8f
-- title:
--   Auto: aux rv complex Endpoint Energy of Real
-- statement:
--   On real inputs the complex raw jump energy is exactly the original real jump energy.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4542-L4565
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4542-L4565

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

theorem Auto.aux_rv_complexEndpointEnergy_ofReal {n J : ℕ} (t : Fin (J + 1) → ℝ)
    (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℝ) :
    complexEndpointEnergy J t χ (fun i x ↦ (f i x : ℂ)) =
      endpointEnergy J t χ f := by sorry
