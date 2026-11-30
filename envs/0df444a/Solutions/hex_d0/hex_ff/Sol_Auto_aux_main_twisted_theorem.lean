-- Prove2me | solution 1 for Auto.aux_main_twisted_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:20:22.182872+00:00
-- url     : https://prove2.me/submissions/092c25b4-f3e4-4e6c-b554-ab4ee9b3a6fa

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
public import Theorems.hex_67.hex_ed.Thm_Auto_twistedAverageAtScale_eq_reduction
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
public import Theorems.hex_92.hex_85.Thm_Auto_mainTwistedTheoremReductionBound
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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    ∀ (J : ℕ), 0 < J → ∀ (t : Fin (J + 1) → ℝ),
      StrictMono t → (∀ j, 0 < t j) →
      ∀ f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ,
        (∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2)) volume = 1) →
        ∑ j : Fin J, eLpNorm
            (fun x ↦ aux_rte_twistedAverageAtScale (t j.succ)
                ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
                (fun i x ↦ f i x) x -
              aux_rte_twistedAverageAtScale (t j.castSucc)
                ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
                (fun i x ↦ f i x) x)
            2 volume ^ 2 ≤
          ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal
            ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) := by
  simpa only [twistedAverageAtScale_eq_reduction,
    Auto.unitIntervalIndicator] using
    Auto.mainTwistedTheoremReductionBound hn
end Auto
