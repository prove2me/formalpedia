-- Prove2me | Theorems.hex_44.hex_e5.Thm_GlobalTheory_CompanionTheory_GodementGaussK_polyK_temperate
-- name    : GlobalTheory.CompanionTheory.GodementGaussK.polyK_temperate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:17.926738+00:00
-- url     : https://prove2.me/theorems/44e575d6-495f-565d-990d-c2f0aa6862b3
-- title:
--   Godement Gauss K: poly K temperate
-- statement:
--   The Godement Gauss K construction uses the poly K temperate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeGaussian.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeGaussian.lean#L89-L94

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_fe.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementGaussK

theorem GlobalTheory.CompanionTheory.GodementGaussK.polyK_temperate (k : ℕ) : (polyK k).HasTemperateGrowth := by sorry
