-- Prove2me | solution 1 for Auto.RawStability.aux_packDifferenceCMLM_coeFn_ae_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:13:54.713851+00:00
-- url     : https://prove2.me/submissions/f948ea70-d217-42b5-92f0-10b07d82ac42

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
public import Theorems.hex_62.hex_2e.Thm_Auto_aux_packLpCMLM_coeFn_ae_of_forall
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
open Auto.RawStability
namespace Auto.RawStability
theorem _root_.solution
    {J : ℕ} {ι Y : Type*} {X : ι → Type*} [Fintype ι]
    [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (B : Fin (J + 1) → ContinuousMultilinearMap ℂ X (Lp ℂ 2 μ)) (x : ∀ i, X i)
    (raw : Fin (J + 1) → Y → ℂ) (hraw : ∀ j, (B j x : Y → ℂ) =ᵐ[μ] raw j) :
    ((aux_packDifferenceCMLM B x : Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod μ)) :
      Fin J × Y → ℂ) =ᵐ[(Measure.count : Measure (Fin J)).prod μ]
      fun z ↦ raw z.1.succ z.2 - raw z.1.castSucc z.2 := by
  unfold aux_packDifferenceCMLM
  refine Auto.aux_packLpCMLM_coeFn_ae_of_forall
    (fun j ↦ B j.succ - B j.castSucc) x
    (fun j y ↦ raw j.succ y - raw j.castSucc y) ?_
  intro j
  change ((B j.succ x - B j.castSucc x : Lp ℂ 2 μ) : Y → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (B j.succ x) (B j.castSucc x),
    hraw j.succ, hraw j.castSucc] with y hsub hsucc hpred
  rw [hsub]
  simpa only [Pi.sub_apply] using congrArg₂ (· - ·) hsucc hpred
end Auto.RawStability
