-- Prove2me | solution 1 for GlobalTheory.FibrePolar.restrict_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:09:40.745206+00:00
-- url     : https://prove2.me/submissions/5ca9af14-d728-46bf-9f07-a1fa0da571fe

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
import Theorems.hex_75.hex_72.Thm_GlobalTheory_IsFibreFamily_lintegral_preimage
import Theorems.hex_43.hex_c6.Thm_GlobalTheory_measure_eq_of_lintegral_eq_on_compactSupport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibrePolar
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
namespace GlobalTheory.FibrePolar
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (f : V → ℝ)
    (O U U' : Set V) (fib fib' : ℝ → Measure V) (β : ℝ)
    (hf : Measurable f) (hO : IsOpen O) (hU : O ⊆ U) (hU' : O ⊆ U')
    (h : IsFibreFamily μ f id U (volume : Measure ℝ) Set.univ fib)
    (h' : IsFibreFamily μ f id U' (volume : Measure ℝ) Set.univ fib') :
    (fib β).restrict O = (fib' β).restrict O := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  have hc0 : ∀ n : Measure V, n.restrict O Oᶜ = 0 := fun n => by
    rw [Measure.restrict_apply hO.measurableSet.compl]; simp
  refine measure_eq_of_lintegral_eq_on_compactSupport _ _ O hO (hc0 _) (hc0 _) ?_
  intro φ hφ hc hs h0
  obtain ⟨hi, hg⟩ := h.2.2 φ hφ hc (hs.trans hU)
  obtain ⟨hi', hg'⟩ := h'.2.2 φ hφ hc (hs.trans hU')
  refine ⟨(hi β trivial).restrict, ?_⟩
  have hφm : Measurable fun v => ENNReal.ofReal (φ v) :=
    ENNReal.measurable_ofReal.comp hφ.measurable
  have hφ0 : ∀ v, v ∉ O → ENNReal.ofReal (φ v) = 0 := by
    intro v hv
    rw [image_eq_zero_of_notMem_tsupport fun h => hv (hs h), ENNReal.ofReal_zero]
  have hr : ∀ n : Measure V, ∫⁻ v in O, ENNReal.ofReal (φ v) ∂n =
      ∫⁻ v, ENNReal.ofReal (φ v) ∂n := fun n =>
    setLIntegral_eq_of_support_subset fun v hv => by
      by_contra hvO; exact hv (hφ0 v hvO)
  rw [hr, hr]
  have c : ContinuousOn (fun b => ∫⁻ v, ENNReal.ofReal (φ v) ∂(fib b)) Set.univ :=
    (ENNReal.continuous_ofReal.comp_continuousOn hg).congr fun b hb =>
      (ofReal_integral_eq_lintegral_ofReal (hi b hb) (Filter.Eventually.of_forall h0)).symm
  have c' : ContinuousOn (fun b => ∫⁻ v, ENNReal.ofReal (φ v) ∂(fib' b)) Set.univ :=
    (ENNReal.continuous_ofReal.comp_continuousOn hg').congr fun b hb =>
      (ofReal_integral_eq_lintegral_ofReal (hi' b hb) (Filter.Eventually.of_forall h0)).symm
  have hae : (fun b => ∫⁻ v, ENNReal.ofReal (φ v) ∂(fib b)) =ᵐ[volume.restrict Set.univ]
      (fun b => ∫⁻ v, ENNReal.ofReal (φ v) ∂(fib' b)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (c.aemeasurable MeasurableSet.univ)
      (c'.aemeasurable MeasurableSet.univ) fun S hS _ => ?_
    rw [Measure.restrict_univ,
      ← IsFibreFamily_lintegral_preimage hf hO hU h _ hφm hφ0 _ hS,
      ← IsFibreFamily_lintegral_preimage hf hO hU' h' _ hφm hφ0 _ hS]
  exact Measure.eqOn_open_of_ae_eq hae isOpen_univ c c' trivial
end GlobalTheory.FibrePolar
