-- Prove2me | Theorems.hex_01.hex_08.Thm_HeightCancellation_stHt
-- name    : HeightCancellation.stHt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:01:18.050509+00:00
-- url     : https://prove2.me/theorems/0108e69f-4116-5c40-8f1d-d1307859b324
-- title:
--   Height Cancellation: st Ht
-- statement:
--   The Height Cancellation construction uses the st Ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/HtCancel.lean#L19-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/HtCancel.lean#L19-L104

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_78.hex_ad.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HodgeCompactPullback
import Definitions.hex_26.hex_13.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPointStatement
import Definitions.hex_43.hex_bd.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_HtCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HcptPullK
noncomputable section
open HeightCancellation
set_option maxHeartbeats 1000000

theorem HeightCancellation.stHt : SquareStatements.StHt := by sorry
