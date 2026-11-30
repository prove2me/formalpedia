-- Prove2me | Theorems.hex_40.hex_9c.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_StokesLimitBound_StokesLimitUnguarded_stokesLimit
-- name    : GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound.StokesLimitUnguarded.stokesLimit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:16:38.080725+00:00
-- url     : https://prove2.me/theorems/409c3fa9-2140-5039-b574-7666c1f96691
-- title:
--   Stokes Limit Unguarded: stokes Limit
-- statement:
--   The Stokes Limit Unguarded construction uses the stokes Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/StokesLimitBound.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/StokesLimitBound.lean#L98-L100

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_ee.hex_8f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_StokesLimitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree

theorem GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound.StokesLimitUnguarded.stokesLimit (h : StokesLimitUnguarded) : StokesLimit := by sorry
