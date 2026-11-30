-- Prove2me | solution 2 for Auto.sum_orderEmbOfFin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:58:45.615226+00:00
-- url     : https://prove2.me/submissions/2c5d75a3-05fd-432e-b62d-de4825cd7f36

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
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {J : ℕ} (s : Finset (Fin J)) (f : Fin J → ℝ) :
    (∑ i, f (s.orderEmbOfFin rfl i)) = ∑ j ∈ s, f j := by
  calc
    (∑ i, f (s.orderEmbOfFin rfl i)) =
        ∑ i, f ((s.orderIsoOfFin rfl i).val) := rfl
    _ = ∑ i : s, f i := by
      exact Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv (fun i : s ↦ f i)
    _ = ∑ j ∈ s, f j := by
      symm
      exact Finset.sum_subtype s (by simp) f
end Auto
