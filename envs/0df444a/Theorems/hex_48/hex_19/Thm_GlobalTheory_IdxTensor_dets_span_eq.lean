-- Prove2me | Theorems.hex_48.hex_19.Thm_GlobalTheory_IdxTensor_dets_span_eq
-- name    : GlobalTheory.IdxTensor.dets_span_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:50:48.917385+00:00
-- url     : https://prove2.me/theorems/4819cb37-eb4e-5adb-b66d-a9fbaa233a3a
-- title:
--   Idx Tensor: dets span eq
-- statement:
--   The Idx Tensor construction uses the dets span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDeterminantSpanSpanEqGeneratorDets.lean#L8-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDeterminantSpanSpanEqGeneratorDets.lean#L8-L57

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_6d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantSpanSpanEqGeneratorDets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IdxTensor

theorem GlobalTheory.IdxTensor.dets_span_eq {F : Type} [Field F] [NumberField F] (p : ℕ) (S : Set (Fin p → F)) :
    GlobalTheory.IdxTensor.dets F p (Submodule.span (𝓞 F) S) =
      Submodule.span (𝓞 F) {d | ∃ y : Fin p → Fin p → F, (∀ i, y i ∈ S) ∧ d = (Matrix.of y).det} := by sorry
