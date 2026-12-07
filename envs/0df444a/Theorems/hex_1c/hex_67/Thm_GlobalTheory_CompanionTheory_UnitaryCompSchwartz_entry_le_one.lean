-- Prove2me | Theorems.hex_1c.hex_67.Thm_GlobalTheory_CompanionTheory_UnitaryCompSchwartz_entry_le_one
-- name    : GlobalTheory.CompanionTheory.UnitaryCompSchwartz.entry_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:07.994684+00:00
-- url     : https://prove2.me/theorems/1c67c38f-124d-53c7-84d3-5782ee9b147b
-- title:
--   Unitary Comp Schwartz: entry le one
-- statement:
--   The Unitary Comp Schwartz construction uses the entry le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLe.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLe.lean#L25-L35

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryCompSchwartz

theorem GlobalTheory.CompanionTheory.UnitaryCompSchwartz.entry_le_one {κ : Matrix (Fin 2) (Fin 2) ℂ} (h : κ * κᴴ = 1) (i j : Fin 2) :
    ‖κ i j‖ ≤ 1 := by sorry
