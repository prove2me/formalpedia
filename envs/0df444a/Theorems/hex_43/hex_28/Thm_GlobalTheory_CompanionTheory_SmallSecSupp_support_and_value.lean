-- Prove2me | Theorems.hex_43.hex_28.Thm_GlobalTheory_CompanionTheory_SmallSecSupp_support_and_value
-- name    : GlobalTheory.CompanionTheory.SmallSecSupp.support_and_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:53.603531+00:00
-- url     : https://prove2.me/theorems/4328309a-681e-56d4-839d-933b0fd931d4
-- title:
--   Small Sec Supp: support and value
-- statement:
--   The Small Sec Supp construction uses the support and value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemCongruenceSubgroupOfEntries.lean#L174-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemCongruenceSubgroupOfEntries.lean#L174-L245

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_b8.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemCongruenceSubgroupOfEntries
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
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSecSupp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SmallSecSupp.support_and_value : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ (W' : GL (Fin 2) F → ℂ) (W : GL (Fin 3) F → ℂ) (n m : ℕ) (C c : ℂ), 1 ≤ n → n ≤ m →
  (∀ (y : F) (g : GL (Fin 2) F), W' (uni2 y * g) = (ψ y : ℂ) * W' g) →
  (∀ g, ∀ u ∈ GLnLocal.congruenceSubgroup F 2 m, W' (g * u) = W' g) →
  (∀ a : Fˣ, (a : F) - 1 ∈ valBall F (n : ℤ) → W' (dg2 a 1) = C) →
  (∀ a : Fˣ, (a : F) - 1 ∉ valBall F (n : ℤ) → W' (dg2 a 1) = 0) →
  (∀ h : GL (Fin 2) F, h.val 1 0 ∈ valBall F (m : ℤ) → h.val 1 1 - 1 ∈ valBall F (m : ℤ) →
    W (GL2LocalData.em h) = c * mp (Matrix.GeneralLinearGroup.det h) (1 / 2) * W' h) →
  (∀ h : GL (Fin 2) F, ¬ (h.val 1 0 ∈ valBall F (m : ℤ) ∧ h.val 1 1 - 1 ∈ valBall F (m : ℤ)) → W (GL2LocalData.em h) = 0) →
  (∀ h, W (GL2LocalData.em h) ≠ 0 → ∃ x : F, ∃ u : GL (Fin 2) F, (u ∈ GLnLocal.congruenceSubgroup F 2 n ∧ u.val 1 0 ∈ valBall F (m : ℤ) ∧ u.val 1 1 - 1 ∈ valBall F (m : ℤ)) ∧ h = uni2 x * u) ∧
  ∀ (x : F) (u : GL (Fin 2) F), u ∈ GLnLocal.congruenceSubgroup F 2 n → u.val 1 0 ∈ valBall F (m : ℤ) → u.val 1 1 - 1 ∈ valBall F (m : ℤ) →
    W (GL2LocalData.em (uni2 x * u)) = (ψ x : ℂ) * (c * C) := by sorry
