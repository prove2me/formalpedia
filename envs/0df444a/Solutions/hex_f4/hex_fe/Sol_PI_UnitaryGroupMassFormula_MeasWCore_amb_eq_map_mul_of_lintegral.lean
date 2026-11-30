-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.MeasWCore.amb_eq_map_mul_of_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:07:31.586321+00:00
-- url     : https://prove2.me/submissions/84b83cad-5a3f-4412-b7ea-d2c9e78b7f5f

import Mathlib
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_60.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ProductDecompositionHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField
namespace PI.UnitaryGroupMassFormula.MeasWCore
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul₂ G] {K N H : Subgroup G} (μK : Measure K) (μN : Measure N) (μH : Measure H)
    [SFinite μN] [SFinite μH]
    (h : ∀ f : G → ENNReal, Measurable f →
      ∫⁻ k, f (k : G) ∂μK = ∫⁻ m, ∫⁻ x, f ((m : G) * (x : G)) ∂μH ∂μN) :
    amb μK = ((amb μN).prod (amb μH)).map (fun p => p.1 * p.2) := by
  ext B hB
  have hf : Measurable (B.indicator (1 : G → ENNReal)) := measurable_one.indicator hB
  have hv : Measurable (Prod.map (Subtype.val : N → G) (Subtype.val : H → G)) :=
    measurable_subtype_coe.prodMap measurable_subtype_coe
  have hm : Measurable (fun p : G × G => p.1 * p.2) := measurable_mul
  calc amb μK B = ∫⁻ x, B.indicator 1 x ∂(amb μK) := (lintegral_indicator_one hB).symm
    _ = ∫⁻ k, B.indicator 1 (k : G) ∂μK := lintegral_map hf measurable_subtype_coe
    _ = ∫⁻ m, ∫⁻ x, B.indicator 1 ((m : G) * (x : G)) ∂μH ∂μN := h _ hf
    _ = ∫⁻ p, B.indicator 1 ((p.1 : G) * (p.2 : G)) ∂(μN.prod μH) :=
        (lintegral_prod _ (hf.comp (hm.comp hv)).aemeasurable).symm
    _ = ∫⁻ q, B.indicator 1 (q.1 * q.2) ∂((μN.prod μH).map
          (Prod.map (Subtype.val : N → G) (Subtype.val : H → G))) :=
        (lintegral_map (hf.comp hm) hv).symm
    _ = ∫⁻ q, B.indicator 1 (q.1 * q.2) ∂((amb μN).prod (amb μH)) := by
        rw [Measure.map_prod_map μN μH measurable_subtype_coe measurable_subtype_coe]
    _ = ∫⁻ x, B.indicator 1 x ∂(((amb μN).prod (amb μH)).map (fun p => p.1 * p.2)) :=
        (lintegral_map hf hm).symm
    _ = (((amb μN).prod (amb μH)).map (fun p => p.1 * p.2)) B := lintegral_indicator_one hB
end PI.UnitaryGroupMassFormula.MeasWCore
