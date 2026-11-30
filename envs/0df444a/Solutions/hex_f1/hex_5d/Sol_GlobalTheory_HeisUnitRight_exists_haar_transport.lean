-- Prove2me | solution 1 for GlobalTheory.HeisUnitRight.exists_haar_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:11.914484+00:00
-- url     : https://prove2.me/submissions/01a5ef7c-6182-4e80-9f2e-0f56d0ab5a45

import Mathlib
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeilCharacterDetEqAbsDetPowStatement
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_5e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.HeisUnitRight
namespace GlobalTheory.HeisUnitRight
theorem _root_.solution {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] (e : X ≃ₜ+ Y)
    (μ : @Measure X (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) :
    ∃ μ' : @Measure Y (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ' ∧
      (∀ f : Y → ℂ, ∫ y, f y ∂μ' = ∫ x, f (e x) ∂μ) ∧ (∀ f : Y → ENNReal, ∫⁻ y, f y ∂μ' = ∫⁻ x, f (e x) ∂μ) := by
  letI : MeasurableSpace X := borel _
  letI : MeasurableSpace Y := borel _
  haveI : BorelSpace X := ⟨rfl⟩
  haveI : BorelSpace Y := ⟨rfl⟩
  exact ⟨μ.map e, e.isAddHaarMeasure_map μ,
    fun f => integral_map_equiv e.toHomeomorph.toMeasurableEquiv f,
    fun f => lintegral_map_equiv f e.toHomeomorph.toMeasurableEquiv⟩
end GlobalTheory.HeisUnitRight
