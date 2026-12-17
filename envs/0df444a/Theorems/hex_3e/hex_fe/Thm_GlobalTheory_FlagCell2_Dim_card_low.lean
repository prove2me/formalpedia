-- Prove2me | Theorems.hex_3e.hex_fe.Thm_GlobalTheory_FlagCell2_Dim_card_low
-- name    : GlobalTheory.FlagCell2.Dim.card_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:14:51.488906+00:00
-- url     : https://prove2.me/theorems/3efe3028-1906-560b-905e-3b6d9e33a45d
-- title:
--   Dim: card low
-- statement:
--   The Dim construction uses the card low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagRefinementBundleDimEqBaseAddCardAboveDiagona.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagRefinementBundleDimEqBaseAddCardAboveDiagona.lean#L25-L32

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFunctionFieldMapFullFlagGenericPoint
import Definitions.hex_44.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleFunctionFieldMapDominatesLocalRing
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunctionFieldIntegralModelExistsIsHomOfMapLocalR
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleMorphismBearsFlagsOfGeneric
import Definitions.hex_0b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleMorphismBijectiveFieldPoints
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagRefinementBundleDimEqBaseAddCardAboveDiagona
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.Dim

theorem GlobalTheory.FlagCell2.Dim.card_low (s : ℕ) : Fintype.card (Low s) = s.choose 2 := by sorry
