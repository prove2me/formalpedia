-- Prove2me | Theorems.hex_27.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_hhFl_monomial_of_ne
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhFl_monomial_of_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:41:41.452512+00:00
-- url     : https://prove2.me/theorems/274de659-ba50-4813-ac34-d1a67a23553e
-- title:
--   Hh Model: hh Fl monomial of ne
-- statement:
--   The Hh Model construction uses the hh Fl monomial of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L18-L22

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

theorem GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhFl_monomial_of_ne (II : IntersectionSystem) (m : Ψ × Fin N →₀ ℕ) (a : ℝ)
    (h : m.degree ≠ GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1) : hhFl Ψ N II (monomial m a) = 0 := by sorry
