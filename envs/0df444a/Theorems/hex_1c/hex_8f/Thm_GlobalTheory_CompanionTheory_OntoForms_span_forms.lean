-- Prove2me | Theorems.hex_1c.hex_8f.Thm_GlobalTheory_CompanionTheory_OntoForms_span_forms
-- name    : GlobalTheory.CompanionTheory.OntoForms.span_forms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:22.345608+00:00
-- url     : https://prove2.me/theorems/1c8fd208-3a8f-5a2f-8b8e-214556bcae4a
-- title:
--   Onto Forms: span forms
-- statement:
--   The Onto Forms construction uses the span forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L212-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L212-L246

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}
variable (K A a)

theorem GlobalTheory.CompanionTheory.OntoForms.span_forms : Submodule.span K {ω : Om K A a | ∃ g₀ g, ω = form K g₀ g} = ⊤ := by sorry
