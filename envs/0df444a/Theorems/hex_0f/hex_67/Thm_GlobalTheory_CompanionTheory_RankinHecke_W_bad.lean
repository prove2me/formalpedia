-- Prove2me | Theorems.hex_0f.hex_67.Thm_GlobalTheory_CompanionTheory_RankinHecke_W_bad
-- name    : GlobalTheory.CompanionTheory.RankinHecke.W_bad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:49.966211+00:00
-- url     : https://prove2.me/theorems/0f67651c-5fe2-5dc4-b03a-570d1eeea773
-- title:
--   Rankin Hecke: W bad
-- statement:
--   The Rankin Hecke construction uses the W bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L286-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L286-L293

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

theorem GlobalTheory.CompanionTheory.RankinHecke.W_bad (hB0 : B0) {v : Pl} {n : ℕ} {ω' : (Qv v)ˣ →* ℂˣ} {φ : G2 → ℂ} {g : G2} {W : GL (Fin 2) (Qv v) → ℂ}
    (hW : LocFn v φ g W)
    (hbad : ∀ x d, GammaZeroLevelMembership n x d → ∀ h, IsLoc2 v x h → ∀ g, φ (g * h) = (ω' d : ℂ) * φ g) :
    ∀ x d, GammaZeroLevelMembership n x d → ∀ g', W (g' * x) = ((ω' d : ℂˣ) : ℂ) * W g' := by sorry
