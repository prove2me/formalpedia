-- Prove2me | Theorems.hex_0e.hex_95.Thm_GlobalTheory_EisM_strip_eq_LSeries
-- name    : GlobalTheory.EisM.strip_eq_LSeries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:33:26.043448+00:00
-- url     : https://prove2.me/theorems/0e95aa7a-ce1c-5b2c-b23a-384c71c565c8
-- title:
--   Eis M: strip eq LSeries
-- statement:
--   The Eis M construction uses the strip eq LSeries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitStripIntegralQExpansionEqLSeries.lean#L18-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitStripIntegralQExpansionEqLSeries.lean#L18-L72

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIteratedStatement
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumParsevalQExpansionHorizontalLineStatement
import Definitions.hex_11.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralQExpansionEqLSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.strip_eq_LSeries : ∀ (h b : ℕ → ℂ) (w : ℝ), 0 < w → PolyB h → PolyB b → h 0 = 0 →
    LSeriesSummable (fun n => conj (h n) * b n) w →
    IntegrableOn (fun τ : ℍ => conj (qs h τ) * qs b τ * ((τ.im ^ (w + 1) : ℝ) : ℂ)) strip →
    ∫ τ in strip, conj (qs h τ) * qs b τ * ((τ.im ^ (w + 1) : ℝ) : ℂ) =
      ((Real.Gamma w / (4 * π) ^ w : ℝ) : ℂ) * LSeries (fun n => conj (h n) * b n) w := by sorry
