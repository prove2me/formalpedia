-- Prove2me | Theorems.hex_3c.hex_6d.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_wh_one
-- name    : GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.wh_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:11:58.400693+00:00
-- url     : https://prove2.me/theorems/3c6dbb86-08e2-5c67-b2c3-c047236f2e07
-- title:
--   Newform Lift Local Whittaker: wh one
-- statement:
--   The Newform Lift Local Whittaker construction uses the wh one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L164-L169

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.wh_one {φ : G2 → ℂ} {G G₀ : G2} {c : ℂ} (h : ∀ t : 𝔸[ℚ], φ (uni2 t * G) = c * φ (uni2 t * G₀)) :
    Wh φ G = c * Wh φ G₀ := by sorry
