-- Prove2me | Theorems.hex_0f.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_hhFl_testPoly_line
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhFl_testPoly_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:38.986195+00:00
-- url     : https://prove2.me/theorems/0f896ce2-3d51-550a-9029-5652b529900d
-- title:
--   Hh Model: hh Fl test Poly line
-- statement:
--   The Hh Model construction uses the hh Fl test Poly line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L76-L90

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhModel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhFl_testPoly_line (II : IntersectionSystem) :
    hhFl Unit 2 II (testPoly 1) =
      II (FlBlock Unit 2) (FlIdx Unit 2) (PFl Unit 2) 2 (fun _ => xLine Unit 2 ((), 1)) := by sorry
