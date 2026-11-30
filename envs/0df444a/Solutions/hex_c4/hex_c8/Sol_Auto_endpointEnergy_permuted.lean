-- Prove2me | solution 1 for Auto.endpointEnergy_permuted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:15:13.569264+00:00
-- url     : https://prove2.me/submissions/692ec014-2747-4494-bcbc-1b5c77326ec0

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
public import Theorems.hex_9b.hex_bf.Thm_Auto_coordinatePerm_measurePreserving
public import Theorems.hex_10.hex_b0.Thm_Auto_twistedAverageAtScale_permuted
public import Theorems.hex_5b.hex_06.Thm_Auto_twistedAverageAtScale_sub_memLp
public import Theorems.hex_7d.hex_76.Thm_Auto_aux_aToLambda_coordinatePerm_measurePreserving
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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (J : ℕ) (t : Fin (J + 1) → ℝ)
    (htpos : ∀ j, 0 < t j)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) :
    endpointEnergy J t unitIntervalKernel (fun i x ↦ permutedSchwartz π f i x) =
      endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) := by
  unfold endpointEnergy
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  let dπ : rteRealVector n → ℝ := fun x ↦
    Auto.rteTwistedAverageAtScale (t j.succ) unitIntervalKernel
        (fun i y ↦ permutedSchwartz π f i y) x -
      Auto.rteTwistedAverageAtScale (t j.castSucc) unitIntervalKernel
        (fun i y ↦ permutedSchwartz π f i y) x
  let d : rteRealVector n → ℝ := fun x ↦
    Auto.rteTwistedAverageAtScale (t j.succ) unitIntervalKernel
        (fun i y ↦ f i y) x -
      Auto.rteTwistedAverageAtScale (t j.castSucc) unitIntervalKernel
        (fun i y ↦ f i y) x
  have hdπ : MemLp dπ 2 volume := by
    exact twistedAverageAtScale_sub_memLp hn (permutedSchwartz π f)
      (htpos j.succ) (htpos j.castSucc)
  have hcomp : eLpNorm (dπ ∘ coordinatePerm π) 2 volume = eLpNorm dπ 2 volume :=
    eLpNorm_comp_measurePreserving hdπ.aestronglyMeasurable
      (coordinatePerm_measurePreserving π)
  have hpoint : dπ ∘ coordinatePerm π = d := by
    funext x
    dsimp [dπ, d, Function.comp_def]
    rw [twistedAverageAtScale_permuted, twistedAverageAtScale_permuted]
  change eLpNorm dπ 2 volume = eLpNorm d 2 volume
  rw [← hpoint]
  exact hcomp.symm
end Auto
