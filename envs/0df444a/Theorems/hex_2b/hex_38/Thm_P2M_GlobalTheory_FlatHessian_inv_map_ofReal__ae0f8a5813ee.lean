-- Prove2me | Theorems.hex_2b.hex_38.Thm_P2M_GlobalTheory_FlatHessian_inv_map_ofReal__ae0f8a5813ee
-- name    : P2M_GlobalTheory_FlatHessian_inv_map_ofReal__ae0f8a5813ee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:00.719866+00:00
-- url     : https://prove2.me/theorems/2b3853a2-3639-435f-be64-b9aa7e575bbf
-- title:
--   P2 M Global Theory Flat Hessian inv map of Real  ae0f8a5813ee: P2 M Global Theory Flat Hessian inv map of Real  ae0f8a5813ee
-- statement:
--   The P2 M Global Theory Flat Hessian inv map of Real  ae0f8a5813ee construction uses the P2 M Global Theory Flat Hessian inv map of Real  ae0f8a5813ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatChernLogHessian.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatChernLogHessian.lean#L24-L32

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_da.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemannStatement
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVerticalStatement
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivativeStatement
import Definitions.hex_87.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatHessian

theorem P2M_GlobalTheory_FlatHessian_inv_map_ofReal__ae0f8a5813ee {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) :
    (Y.map (fun t : ℝ => (t : ℂ)))⁻¹ = Y⁻¹.map (fun t : ℝ => (t : ℂ)) := by sorry

alias «GlobalTheory».«FlatHessian».«inv_map_ofReal'» := P2M_GlobalTheory_FlatHessian_inv_map_ofReal__ae0f8a5813ee
