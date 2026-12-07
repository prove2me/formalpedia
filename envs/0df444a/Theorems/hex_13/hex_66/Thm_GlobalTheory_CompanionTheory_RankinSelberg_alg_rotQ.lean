-- Prove2me | Theorems.hex_13.hex_66.Thm_GlobalTheory_CompanionTheory_RankinSelberg_alg_rotQ
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.alg_rotQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:38.10348+00:00
-- url     : https://prove2.me/theorems/1366929e-9621-5f69-842a-292f566921a7
-- title:
--   Rankin Selberg: alg rot Q
-- statement:
--   The Rankin Selberg construction uses the alg rot Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L70-L75

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg

theorem GlobalTheory.CompanionTheory.RankinSelberg.alg_rotQ (ξ : Fin 2 → ℚ) :
    (fun i => algebraMap ℚ 𝔸[ℚ] (rotQ ξ i)) =
      (fun i => algebraMap ℚ 𝔸[ℚ] (ξ i)) ᵥ* (((w0 : G2)⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) := by sorry
