-- Prove2me | Theorems.hex_2e.hex_f8.Thm_GlobalTheory_CompanionTheory_GE_Step_Maps_restrictTop_whole
-- name    : GlobalTheory.CompanionTheory.GE.Step.Maps.restrictTop_whole
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:58:22.295699+00:00
-- url     : https://prove2.me/theorems/2ef8f971-ce9b-5f00-8b9b-695683d81301
-- title:
--   Maps: restrict Top whole
-- statement:
--   The Maps construction uses the restrict Top whole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L34-L36

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_2e.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
  GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step GlobalTheory.CompanionTheory.GE.Step.Maps
variable {X : Scheme.{0}} {P : X.Modules}

theorem GlobalTheory.CompanionTheory.GE.Step.Maps.restrictTop_whole (r : Γ(X, ⊤)) : restrictTop (X := X) ⊤ r = r := by sorry
