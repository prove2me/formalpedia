-- Prove2me | Theorems.hex_43.hex_a3.Thm_GlobalTheory_CompanionTheory_GJTwo_WhB_whittaker_bound_det_one
-- name    : GlobalTheory.CompanionTheory.GJTwo.WhB.whittaker_bound_det_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:10.205834+00:00
-- url     : https://prove2.me/theorems/43a346d6-7b80-548a-9d30-416bed4b6568
-- title:
--   Wh B: whittaker bound det one
-- statement:
--   The Wh B construction uses the whittaker bound det one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L121-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L121-L152

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.WhB

theorem GlobalTheory.CompanionTheory.GJTwo.WhB.whittaker_bound_det_one : (ForT fun F _ _ _ _ _ _ ψ ω G V' => ∀ W ∈ V', ∀ ε : ℝ, 0 < ε → ∃ C B : ℝ, 0 ≤ C ∧
  ∀ (y : Fˣ) (g : GL (Fin 2) F), (g.val).det = 1 →
    ‖W (dg2 y 1 * g)‖ ≤ C * ((modulus (y : F) : ℝ) / GlobalTheory.CompanionTheory.GJTwo.mx (fun j => g.val 1 j) ^ 2) ^ (1 / 2 - ε) ∧
    (W (dg2 y 1 * g) ≠ 0 → (modulus (y : F) : ℝ) / GlobalTheory.CompanionTheory.GJTwo.mx (fun j => g.val 1 j) ^ 2 ≤ B)) := by sorry
