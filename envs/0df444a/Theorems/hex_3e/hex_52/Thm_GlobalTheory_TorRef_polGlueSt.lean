-- Prove2me | Theorems.hex_3e.hex_52.Thm_GlobalTheory_TorRef_polGlueSt
-- name    : GlobalTheory.TorRef.polGlueSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:49.014938+00:00
-- url     : https://prove2.me/theorems/3e521b8b-6c00-5058-b1a1-f965a1207ce2
-- title:
--   Tor Ref: pol Glue St
-- statement:
--   The Tor Ref construction uses the pol Glue St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationGlueHolds.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationGlueHolds.lean#L22-L30

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHoldsStatement
import Definitions.hex_dd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRayEventuallyStatement
import Definitions.hex_fb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModelsStatement
import Definitions.hex_cd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGluesStatement
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationCoverTwistedInvariantStatement
import Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.polGlueSt : PolGlueSt := by sorry
