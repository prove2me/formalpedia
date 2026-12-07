-- Prove2me | Theorems.hex_01.hex_95.Thm_GlobalTheory_CompanionTheory_RankinHecke_congruence_local_component_of_global
-- name    : GlobalTheory.CompanionTheory.RankinHecke.congruence_local_component_of_global
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:25.333301+00:00
-- url     : https://prove2.me/theorems/0195dcff-0c27-54f9-a347-2ae15e1a672d
-- title:
--   Rankin Hecke: congruence local component of global
-- statement:
--   The Rankin Hecke construction uses the congruence local component of global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L133-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L133-L183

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

theorem GlobalTheory.CompanionTheory.RankinHecke.congruence_local_component_of_global (hB0 : B0) (N : ℕ) [NeZero N] {v : Pl} (hv : pOf v ∣ N) {u : AdelicGLn.FiniteAdelicGL ℚ 2}
    (hu : u ∈ Gamma0Level N) : ∃ d, GammaZeroLevelMembership (N.factorization (pOf v)) (finAt v (finEmb ℚ 2 u)) d := by sorry
