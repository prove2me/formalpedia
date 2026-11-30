-- Prove2me | solution 1 for Auto.aux_endpointExponent_eq_of_reciprocal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:18:41.214139+00:00
-- url     : https://prove2.me/submissions/caa3693d-a6e5-427d-865f-f930dfd2a577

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
public import Theorems.hex_b6.hex_23.Thm_Auto_aux_targetExponent_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {m : ℕ}
    (hreciprocal : ∀ i : Fin (m + 1),
      ((mainEndpointExponent (m + 1) i)⁻¹).toReal =
        endpointReciprocalVector (m + 1) i)
    (π : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    Auto.multilinearExponentOfReciprocal
        (fun j ↦ endpointReciprocalVector (m + 1) (π j)) i =
      mainEndpointExponent (m + 1) (π i) := by
  let q : Fin (m + 1) → ℝ≥0∞ := fun j ↦ mainEndpointExponent (m + 1) (π j)
  have hq : ∀ j, 1 ≤ q j := by
    intro j
    unfold q mainEndpointExponent
    exact one_le_pow₀ (by norm_num)
  have hqtop : ∀ j, q j ≠ ∞ := by
    intro j
    unfold q mainEndpointExponent
    exact ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hqrec : (fun j ↦ endpointReciprocalVector (m + 1) (π j)) =
      fun j ↦ ((q j)⁻¹).toReal := by
    funext j
    exact (hreciprocal (π j)).symm
  rw [hqrec]
  exact aux_targetExponent_eq q hq hqtop i
end Auto
