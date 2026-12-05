-- Prove2me | Theorems.hex_0b.hex_92.Thm_GlobalTheory_CompanionTheory_GE_Step_Maps_le_pullback_of_factors
-- name    : GlobalTheory.CompanionTheory.GE.Step.Maps.le_pullback_of_factors
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:58:09.148297+00:00
-- url     : https://prove2.me/theorems/0b92ff39-8bd0-591e-8683-15e459b33053
-- title:
--   Maps: le pullback of factors
-- statement:
--   The Maps construction uses the le pullback of factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L17-L22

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

theorem GlobalTheory.CompanionTheory.GE.Step.Maps.le_pullback_of_factors {Y T : Subobject P} (φ : P ⟶ P) (h : T.Factors (Y.arrow ≫ φ)) :
    Y ≤ (Subobject.pullback φ).obj T := by sorry
