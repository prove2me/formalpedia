-- Prove2me | Theorems.hex_47.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_hhFl_X_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhFl_X_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:46.773548+00:00
-- url     : https://prove2.me/theorems/473cee5b-6320-53c4-81ea-fe411c2b1bba
-- title:
--   Hh Model: hh Fl X pow
-- statement:
--   The Hh Model construction uses the hh Fl X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L92-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L92-L109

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

theorem GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhFl_X_pow (II : IntersectionSystem) (p : Ψ × Fin N) :
    hhFl Ψ N II (X p ^ (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1)) = (-1) ^ (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1) *
      II (FlBlock Ψ N) (FlIdx Ψ N) (PFl Ψ N) (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1) (fun _ => xLine Ψ N p) := by sorry
