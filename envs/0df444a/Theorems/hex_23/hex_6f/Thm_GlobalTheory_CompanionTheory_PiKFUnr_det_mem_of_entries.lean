-- Prove2me | Theorems.hex_23.hex_6f.Thm_GlobalTheory_CompanionTheory_PiKFUnr_det_mem_of_entries
-- name    : GlobalTheory.CompanionTheory.PiKFUnr.det_mem_of_entries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:40.04948+00:00
-- url     : https://prove2.me/theorems/236f4871-0b49-578e-9f48-8a63a15debbb
-- title:
--   Pi KFUnr: det mem of entries
-- statement:
--   The Pi KFUnr construction uses the det mem of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldInducedMaxCompactVector.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldInducedMaxCompactVector.lean#L24-L28

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiKFUnr

theorem GlobalTheory.CompanionTheory.PiKFUnr.det_mem_of_entries {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {g : Matrix (Fin 2) (Fin 2) K} (h : ∀ i j, g i j ∈ 𝒪[K]) :
    g.det ∈ 𝒪[K] := by sorry
