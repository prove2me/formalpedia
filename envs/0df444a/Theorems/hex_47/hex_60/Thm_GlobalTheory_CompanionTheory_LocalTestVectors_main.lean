-- Prove2me | Theorems.hex_47.hex_60.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_main
-- name    : GlobalTheory.CompanionTheory.LocalTestVectors.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:48.164037+00:00
-- url     : https://prove2.me/theorems/4760e730-40f0-5be1-bd40-b480803daab0
-- title:
--   Local Test Vectors: main
-- statement:
--   The Local Test Vectors construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestVectorNonvanishingLocal.lean#L191-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestVectorNonvanishingLocal.lean#L191-L229

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LocalTestVectors

theorem GlobalTheory.CompanionTheory.LocalTestVectors.main : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  (ψ : AddChar F Circle) (W : GL (Fin 3) F → ℂ) (Wt : GL (Fin 2) F → ℂ) (S : Set (GL (Fin 2) F)) (C₁ C₂ : ℂ),
  IsOpen S → (1 : GL (Fin 2) F) ∈ S → S ⊆ GL2LocalData.K2 F → C₁ ≠ 0 → C₂ ≠ 0 →
  (∀ h, W (GL2LocalData.em h) ≠ 0 → ∃ x, ∃ u ∈ S, h = uni2 x * u) →
  (∀ x, ∀ u ∈ S, W (GL2LocalData.em (uni2 x * u)) = (ψ x : ℂ) * C₁) →
  (∀ x, ∀ u ∈ S, Wt (uni2 x * u) = ((ψ⁻¹ x : Circle) : ℂ) * C₂) →
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ s : ℂ, GL2LocalData.zetaGL3GL2 ψ W Wt s = κ := by sorry
