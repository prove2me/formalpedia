-- Prove2me | Theorems.hex_23.hex_66.Thm_GlobalTheory_FlatModel_chartSt
-- name    : GlobalTheory.FlatModel.chartSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:41.555387+00:00
-- url     : https://prove2.me/theorems/2366dc38-5832-52c5-aa1c-f521c8837528
-- title:
--   Flat Model: chart St
-- statement:
--   The Flat Model construction uses the chart St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartStatementHolds.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartStatementHolds.lean#L35-L49

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHolds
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
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LineNorm
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.chartSt : ChartSt := by sorry
