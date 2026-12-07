-- Prove2me | Theorems.hex_07.hex_f0.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_intInd_hasCompactSupport
-- name    : GlobalTheory.CompanionTheory.SphTheta.InertAsm.intInd_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:32:09.960907+00:00
-- url     : https://prove2.me/theorems/07f0e5d3-2df2-5539-a73d-8d812150a52e
-- title:
--   Inert Asm: int Ind has Compact Support
-- statement:
--   The Inert Asm construction uses the int Ind has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdEqZeroOfModulusEqOne.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdEqZeroOfModulusEqOne.lean#L54-L58

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertAsm
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GlobalTheory.CompanionTheory.SphTheta.InertAsm.intInd_hasCompactSupport : HasCompactSupport (intInd : K → ℂ) := by sorry
