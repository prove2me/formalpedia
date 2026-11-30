-- Prove2me | solution 1 for Auto.permuted_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:12:03.811607+00:00
-- url     : https://prove2.me/submissions/2304a78e-8757-4def-9b23-a852abc8fbaa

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
public import Theorems.hex_c0.hex_b6.Thm_Auto_coordinatePerm_symm_translate
public import Theorems.hex_dd.hex_45.Thm_Auto_permutedSchwartz_apply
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
theorem _root_.solution {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) (x : rteRealVector n) (s : ℝ) :
    (∏ k, permutedSchwartz π f k
        (coordinatePerm π x + s • coordinateAxis k)) =
      ∏ i, f i (x + s • coordinateAxis i) := by
  let g : Fin n → ℝ := fun k ↦ permutedSchwartz π f k
    (coordinatePerm π x + s • coordinateAxis k)
  change (∏ k, g k) = _
  calc
    ∏ k, g k = ∏ i, g (π i) := (Equiv.prod_comp π g).symm
    _ = ∏ i, f i (x + s • coordinateAxis i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [g, permutedSchwartz_apply, coordinatePerm_symm_translate,
        Equiv.symm_apply_apply]
end Auto
