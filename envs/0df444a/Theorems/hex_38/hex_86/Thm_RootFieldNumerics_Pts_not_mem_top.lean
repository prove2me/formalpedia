-- Prove2me | Theorems.hex_38.hex_86.Thm_RootFieldNumerics_Pts_not_mem_top
-- name    : RootFieldNumerics.Pts.not_mem_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:22:17.273141+00:00
-- url     : https://prove2.me/theorems/388638c8-ee67-5f3e-8c2b-9fea2a7b8d67
-- title:
--   Pts: not mem top
-- statement:
--   The Pts construction uses the not mem top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IsHolToOfLocal.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IsHolToOfLocal.lean#L29-L31

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
import Definitions.hex_1e.hex_29.Def_Development_WeilBound_CoreStatements_VolumeEquality_HolNull
import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm
import Definitions.hex_a1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodenseStatement
import Definitions.hex_0a.hex_0b.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsHolToOfLocal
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
open AlgebraicGeometry CategoryTheory NumberField Filter Topology Matrix
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open RootFieldNumerics.Pts

theorem RootFieldNumerics.Pts.not_mem_top {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (w : (Σ k, ι k) → ℂ) :
    w ∉ mcPts (⊤ : Ideal (MRing ι)) := by sorry
