-- Prove2me | Theorems.hex_17.hex_75.Thm_GlobalTheory_CompanionTheory_HeckePartial_half
-- name    : GlobalTheory.CompanionTheory.HeckePartial.half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:00.756143+00:00
-- url     : https://prove2.me/theorems/17757ba3-65d3-5eab-8ca1-8162b62aa6b1
-- title:
--   Hecke Partial: half
-- statement:
--   The Hecke Partial construction uses the half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalFunctionalEquationH1.lean#L360-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalFunctionalEquationH1.lean#L360-L364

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

theorem GlobalTheory.CompanionTheory.HeckePartial.half (hE : E2) (hU : ∀ (c : HeckeCharacter ℚ) (v : Pl), IsUnit1 (localChar c v)) (c : HeckeCharacter ℚ) (S : Finset Pl)
    (hS : ∀ v ∉ S, IsUnramifiedChar (localChar c v)) {s : ℂ} (hs : 1 < s.re) :
    c.LFunction s * ∏ v ∈ S, (localLFactor (localChar c v) s)⁻¹ = Lp c S s := by sorry
