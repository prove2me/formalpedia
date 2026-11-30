-- Prove2me | Theorems.hex_1f.hex_ca.Thm_GlobalTheory_gaussian_selfPairing_pos
-- name    : GlobalTheory.gaussian_selfPairing_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:54:05.410853+00:00
-- url     : https://prove2.me/theorems/1fcadff7-fd10-479b-99cb-1b237d314024
-- title:
--   Global Theory: gaussian self Pairing pos
-- statement:
--   The Global Theory construction uses the gaussian self Pairing pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormConstMulInner.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormConstMulInner.lean#L9-L21

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_cb.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormConstMulInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
open GlobalTheory

theorem GlobalTheory.gaussian_selfPairing_pos (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ (∫ x, GroundTheory.Global.gaussianSchwartz (EuclideanSpace ℝ (Fin n)) x *
      starRingEnd ℂ (GroundTheory.Global.gaussianSchwartz (EuclideanSpace ℝ (Fin n)) x)) = (r : ℂ) := by sorry
