-- Prove2me | solution 1 for Auto.RawStability.aux_complexEndpointEnergy_congr_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:10.204603+00:00
-- url     : https://prove2.me/submissions/80b42cfe-17a1-4ff4-8289-6970cd6473f5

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
open Auto.RawStability
namespace Auto.RawStability
theorem _root_.solution
    {n J : ℕ} (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (f g : Fin n → rteRealVector n → ℂ)
    (hfg : ∀ i, f i =ᵐ[volume] g i) :
    complexEndpointEnergy J t unitIntervalKernel f =
      complexEndpointEnergy J t unitIntervalKernel g := by
  unfold complexEndpointEnergy
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun u : ℝ≥0∞ ↦ u ^ 2)
  apply eLpNorm_congr_ae
  have hsucc := aux_complexTwistedAverage_congr_ae
    (scaleKernel (t j.succ) unitIntervalKernel)
    (aux_scaleKernel_unitInterval_integrable (htpos j.succ))
    (aux_scaleKernel_unitInterval_nonneg (htpos j.succ)) f g hfg
  have hpred := aux_complexTwistedAverage_congr_ae
    (scaleKernel (t j.castSucc) unitIntervalKernel)
    (aux_scaleKernel_unitInterval_integrable (htpos j.castSucc))
    (aux_scaleKernel_unitInterval_nonneg (htpos j.castSucc)) f g hfg
  filter_upwards [hsucc, hpred] with x hs hp
  simpa [complexTwistedAverageAtScale] using congrArg₂ (· - ·) hs hp
end Auto.RawStability
