-- Prove2me | solution 1 for Auto.map_tailOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:25.957128+00:00
-- url     : https://prove2.me/submissions/2cab7c63-0bf7-4631-966f-3b80358c5733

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
theorem _root_.solution (m : ℕ) (I : Finset (Fin (m + 1))) :
    (tailOf m I).map (Fin.succEmb m) = I.erase 0 := by
  ext i
  simp only [Finset.mem_map, Finset.mem_erase, tailOf]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp hj⟩
  · rintro ⟨hi0, hiI⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    exact ⟨j, Finset.mem_preimage.mpr hiI, rfl⟩
end Auto
