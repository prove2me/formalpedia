-- Prove2me | Theorems.hex_33.hex_85.Thm_GlobalTheory_CompanionTheory_MixZ_curveInt
-- name    : GlobalTheory.CompanionTheory.MixZ.curveInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:24:02.275391+00:00
-- url     : https://prove2.me/theorems/33851365-788d-58e8-8870-6999e5de2550
-- title:
--   Mix Z: curve Int
-- statement:
--   The Mix Z construction uses the curve Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCurveIntersectionFormula.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCurveIntersectionFormula.lean#L14-L29

import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_22.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartSingleton
import Definitions.hex_9e.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCurveIntersectionFormula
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
open CategoryTheory AlgebraicGeometry MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ

theorem GlobalTheory.CompanionTheory.MixZ.curveInt : CurveInt := by sorry
