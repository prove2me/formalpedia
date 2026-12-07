-- Prove2me | Theorems.hex_33.hex_3f.Thm_GlobalTheory_CompanionTheory_GodementFE_stronglyMeasurable_whittakerGL2_diag
-- name    : GlobalTheory.CompanionTheory.GodementFE.stronglyMeasurable_whittakerGL2_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:24.242963+00:00
-- url     : https://prove2.me/theorems/333f47e5-ec07-5f68-9dbb-49a7c24a9a9c
-- title:
--   Godement FE: strongly Measurable whittaker GL2 diag
-- statement:
--   The Godement FE construction uses the strongly Measurable whittaker GL2 diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableWhittakerDiagUnits.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableWhittakerDiagUnits.lean#L39-L55

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.stronglyMeasurable_whittakerGL2_diag (k : ℕ) (f : SchwartzMap (Fin 2 → ℂ) ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    StronglyMeasurable fun a : ℂ => W2 k f (d2 a * g) := by sorry
