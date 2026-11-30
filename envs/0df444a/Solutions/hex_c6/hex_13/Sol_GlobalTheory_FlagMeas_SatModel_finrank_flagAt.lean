-- Prove2me | solution 1 for GlobalTheory.FlagMeas.SatModel.finrank_flagAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:47.971358+00:00
-- url     : https://prove2.me/submissions/c799817c-5d8b-4724-a0e3-78b79f69e935

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Theorems.hex_21.hex_95.Thm_GlobalTheory_FlagMeas_SatModel_finrank_span_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SatModel
open Formalism.MainNotions.S GlobalTheory.Count
namespace GlobalTheory.FlagMeas.SatModel
theorem _root_.solution (I : AutInst) {a : ℕ} (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E))
    (v : InfinitePlace I.F) (i : Fin (a + 1)) :
    Module.finrank ℂ (flagAt I S v i) = Formalism.HN.rkK (S i) := by
  have hu : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
  have hinj : Function.Injective (Matrix.mulVecLin (I.P v)⁻¹) :=
    Matrix.mulVec_injective_iff_isUnit.2 (Matrix.isUnit_nonsing_inv_iff.2 (I.P_unit v))
  have : flagAt I S v i = (Submodule.span ℂ ((fun y : Fin I.n → I.E => fun l => I.φ v (y l)) '' (S i : Set _))).map
      (Matrix.mulVecLin (I.P v)⁻¹) := by
    rw [Submodule.map_span, Set.image_image]; rfl
  rw [this, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_span_image]
  rfl
end GlobalTheory.FlagMeas.SatModel
