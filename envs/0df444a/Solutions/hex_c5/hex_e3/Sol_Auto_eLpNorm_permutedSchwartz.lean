-- Prove2me | solution 1 for Auto.eLpNorm_permutedSchwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:08:44.356842+00:00
-- url     : https://prove2.me/submissions/4d958227-6b95-4019-bfdc-4e8af6b1a6d7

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
namespace Auto
theorem _root_.solution {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) (i : Fin n) (p : ℝ≥0∞) :
    eLpNorm (permutedSchwartz π f i) p volume =
      eLpNorm (f (π.symm i)) p volume := by
  have hmp : MeasurePreserving (coordinatePerm π).symm volume volume :=
    LinearIsometryEquiv.measurePreserving (coordinatePerm π).symm
  change eLpNorm (fun x ↦ f (π.symm i) ((coordinatePerm π).symm x)) p volume = _
  exact eLpNorm_comp_measurePreserving (f (π.symm i)).continuous.aestronglyMeasurable hmp
end Auto
