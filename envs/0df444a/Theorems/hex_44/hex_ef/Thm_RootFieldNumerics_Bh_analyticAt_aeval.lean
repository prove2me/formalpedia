-- Prove2me | Theorems.hex_44.hex_ef.Thm_RootFieldNumerics_Bh_analyticAt_aeval
-- name    : RootFieldNumerics.Bh.analyticAt_aeval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:29:31.944698+00:00
-- url     : https://prove2.me/theorems/44ef654a-0c0b-5274-93b3-50a00b4aea86
-- title:
--   Bh: analytic At aeval
-- statement:
--   The Bh construction uses the analytic At aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AnalyticAtAeval.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AnalyticAtAeval.lean#L13-L18

import Definitions.hex_64.hex_39.Def_Development_WeilBound_CoreStatements_FlagImmersions_NeZeroOfHasVal
import Definitions.hex_ee.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsInverse
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
import Definitions.hex_e4.hex_a6.Def_Development_WeilBound_CoreStatements_FlagImmersions_AnalyticAtAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open AlgebraicGeometry CategoryTheory NumberField Filter Topology MvPolynomial
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB Bh

theorem RootFieldNumerics.Bh.analyticAt_aeval {σ : Type} {n : ℕ} {f : σ → (Fin n → ℂ) → ℂ} {t : Fin n → ℂ} (h : ∀ q, AnalyticAt ℂ (f q) t)
    (p : MvPolynomial σ ℤ) : AnalyticAt ℂ (fun u => aeval (fun q => f q u) p) t := by sorry
