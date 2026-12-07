-- Prove2me | Theorems.hex_35.hex_a1.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_PtB_main
-- name    : GlobalTheory.CompanionTheory.GL2Unfolding.PtB.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:56.941301+00:00
-- url     : https://prove2.me/theorems/35a19c0d-8652-5d60-b87b-ccaa74b2297c
-- title:
--   Pt B: main
-- statement:
--   The Pt B construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OuterZetaIntegrandBound.lean#L65-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OuterZetaIntegrandBound.lean#L65-L130

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Definitions.hex_91.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OuterZetaIntegrandBound
import Theorems.hex_d8.hex_69.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GL2Unfolding.PtB

theorem GlobalTheory.CompanionTheory.GL2Unfolding.PtB.main : ForS fun F _ _ _ _ _ _ ψ => ∀ (W₀ W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ) (C₀ C₁ C₂ B R ε : ℝ),
  0 ≤ C₀ → 0 ≤ C₁ → 0 ≤ C₂ → 0 < ε → ε < 1 / 2 →
  (∀ (a : Fˣ) g, W₀ (dg2 a a * g) = W₀ g) →
  (∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2, ‖W₀ (dg2 a 1 * k)‖ ≤ C₀ * (modulus (a : F) : ℝ) ^ (1 / 2 - ε) ∧
    (W₀ (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B)) →
  (∀ h : GL (Fin 2) F, ‖W' h‖ ≤ C₁ * ((modulus (h.val).det : ℝ) / mx (e2r h) ^ 2) ^ (1 / 2 - ε)) →
  (∀ A ξ, ‖pFT ψ Φ A ξ‖ ≤ C₂ ∧ (pFT ψ Φ A ξ ≠ 0 → (∀ i j, (modulus (A i j) : ℝ) ≤ R) ∧ mx ξ ≤ R)) →
  ∀ (g : GL (Fin 2) F) (p : Fˣ × Fˣ × GL (Fin 2) F), p.2.2 ∈ K2 F →
    ‖Bq ψ W₀ W' Φ s g (hI p)‖ ≤ C₀ * C₁ * C₂ * Mj R B s.re ε g p := by sorry
