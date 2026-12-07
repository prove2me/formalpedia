-- Prove2me | Theorems.hex_24.hex_ba.Thm_GlobalTheory_CompanionTheory_HeckePartial_fe_core
-- name    : GlobalTheory.CompanionTheory.HeckePartial.fe_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:09.478754+00:00
-- url     : https://prove2.me/theorems/24ba56cf-0535-5107-87bb-a2739e810a99
-- title:
--   Hecke Partial: fe core
-- statement:
--   The Hecke Partial construction uses the fe core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalFunctionalEquationH1.lean#L366-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalFunctionalEquationH1.lean#L366-L410

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar partialLFunction coe_localChar continuous_localChar)
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckePartial

theorem GlobalTheory.CompanionTheory.HeckePartial.fe_core (hψ : ∀ v, IsStd (localAdelicChar ℚ v)) (c : HeckeCharacter ℚ) (δ : Bool) (S : Finset Pl)
    (hc : IsOfFinOrder c) (hsgn : ∀ w : InfinitePlace ℚ, (c.infiniteComponent w (-1) : ℂ) = if δ then -1 else 1)
    (hsgn' : ∀ w : InfinitePlace ℚ, (c⁻¹.infiniteComponent w (-1) : ℂ) = if δ then -1 else 1)
    (hS : ∀ v ∉ S, IsUnramifiedChar (localChar c v)) {G G' : ℂ → ℂ}
    (hG : ∀ s, Strip s → G s * (c.discrNormConductor : ℂ) ^ (s / 2) * c.gammaFactor s = (s - 1) * c.completedLFunction s)
    (hG' : ∀ s, Strip s → G' s * (c⁻¹.discrNormConductor : ℂ) ^ (s / 2) * c⁻¹.gammaFactor s =
      (s - 1) * c⁻¹.completedLFunction s) {s : ℂ} (hs : Strip s) :
    -s * G s * Complex.Gammaℝ (s + if δ then 1 else 0) = (s - 1) * ((if δ then -Complex.I else 1) *
      Complex.Gammaℝ (1 - s + if δ then 1 else 0)) *
      (∏ v ∈ S, localEpsilon (localChar c v) (localAdelicChar ℚ v) s) * G' (1 - s) := by sorry
