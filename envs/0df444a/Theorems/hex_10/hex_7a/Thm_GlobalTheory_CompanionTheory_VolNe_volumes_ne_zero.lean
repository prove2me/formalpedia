-- Prove2me | Theorems.hex_10.hex_7a.Thm_GlobalTheory_CompanionTheory_VolNe_volumes_ne_zero
-- name    : GlobalTheory.CompanionTheory.VolNe.volumes_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:14.645724+00:00
-- url     : https://prove2.me/theorems/107a9c85-e471-5c1e-80b3-f01d800fd1ef
-- title:
--   Vol Ne: volumes ne zero
-- statement:
--   The Vol Ne construction uses the volumes ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VolumesNeZero.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VolumesNeZero.lean#L17-L57

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_ba.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumesNeZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VolNe

theorem GlobalTheory.CompanionTheory.VolNe.volumes_ne_zero : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle),
  (∀ k : ℤ, (selfDualMeasure ψ).real (valBall F k : Set F) ≠ 0) ∧
  (∀ n : ℕ, 1 ≤ n → (multHaar F).real {h : Fˣ | (h : F) - 1 ∈ valBall F (n : ℤ)} ≠ 0) ∧
  (∀ m : ℕ, (LFS.hG ψ).real (GLnLocal.congruenceSubgroup F 2 m : Set (GL (Fin 2) F)) ≠ 0) := by sorry
