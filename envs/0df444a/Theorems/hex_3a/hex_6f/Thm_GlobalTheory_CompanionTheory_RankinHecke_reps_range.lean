-- Prove2me | Theorems.hex_3a.hex_6f.Thm_GlobalTheory_CompanionTheory_RankinHecke_reps_range
-- name    : GlobalTheory.CompanionTheory.RankinHecke.reps_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:22.79866+00:00
-- url     : https://prove2.me/theorems/3a6f8099-dcb4-5b52-abc9-7d5fb8504813
-- title:
--   Rankin Hecke: reps range
-- statement:
--   The Rankin Hecke construction uses the reps range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L53-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L53-L116

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinHecke.reps_range (hB0 : B0) (hC1 : C1) (v : Pl) (ϖ : (Qv v)ˣ) (hϖ : (ϖ : Qv v) = (pOf v : ℕ)) :
    Reps ϖ ((Finset.range (pOf v)).image (fun b : ℕ => (b : Qv v))) ∧
      Set.InjOn (fun b : ℕ => (b : Qv v)) (Finset.range (pOf v) : Set ℕ) := by sorry
