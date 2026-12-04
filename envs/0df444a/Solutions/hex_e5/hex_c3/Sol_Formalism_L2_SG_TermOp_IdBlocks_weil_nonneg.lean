-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.weil_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:03.090612+00:00
-- url     : https://prove2.me/submissions/f690e6d0-3cbe-438c-a551-962224a8f77b

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (μG μS ν : Measure G) [SFinite μS]
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂μS) ∂ν)
    (f : G → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μG) :
    (∀ᵐ x ∂ν, Integrable (fun s => f (s * x)) μS) ∧ Integrable (fun x => ∫ s, f (s * x) ∂μS) ν ∧
      ∫ x, f x ∂μG = ∫ x, ∫ s, f (s * x) ∂μS ∂ν := by
  set F : G → ℝ≥0∞ := fun x => ∫⁻ s, ENNReal.ofReal (f (s * x)) ∂μS with hFdef
  have hFm : Measurable F := by
    have : Measurable (Function.uncurry fun x s => ENNReal.ofReal (f (s * x))) :=
      ENNReal.measurable_ofReal.comp (hf.comp (measurable_snd.mul measurable_fst))
    exact this.lintegral_prod_right'
  have hW := hweil (fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hf)
  have hlt : ∫⁻ x, F x ∂ν < ⊤ := by
    show ∫⁻ x, ∫⁻ s, ENNReal.ofReal (f (s * x)) ∂μS ∂ν < ⊤
    rw [← hW]; exact hfi.lintegral_lt_top
  have hae : ∀ᵐ x ∂ν, F x < ⊤ := ae_lt_top hFm hlt.ne
  have hint : ∀ x, ∫ s, f (s * x) ∂μS = (F x).toReal := fun x =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun s => h0 _)
      (hf.comp (measurable_mul_const x)).aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with x hx
    refine ⟨(hf.comp (measurable_mul_const x)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have e : ∀ s, ‖f (s * x)‖ₑ = ENNReal.ofReal (f (s * x)) := fun s => by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    simp_rw [e]
    exact hx
  · simp_rw [hint]
    exact integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hlt.ne
  · simp_rw [hint]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf.aestronglyMeasurable,
      integral_toReal hFm.aemeasurable hae]
    congr 1
end Formalism.L2.SG.TermOp.IdBlocks
