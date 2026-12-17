-- Prove2me | Theorems.hex_20.hex_b5.Thm_GlobalTheory_UTau0_GenTr_toUnit_TK_left
-- name    : GlobalTheory.UTau0.GenTr.toUnit_TK_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:06.664512+00:00
-- url     : https://prove2.me/theorems/20b58a47-ae65-5eb8-94cb-b1284c408b6d
-- title:
--   Gen Tr: to Unit TK left
-- statement:
--   The Gen Tr construction uses the to Unit TK left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationPreDataLawsOfGeneratorValues.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationPreDataLawsOfGeneratorValues.lean#L32-L34

import Mathlib
import Definitions.hex_14.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalTau
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationPreDataLawsOfGeneratorValues
import Theorems.hex_03.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_toUnit_TK_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UTau0
open GlobalTheory.UTau0.GenTr

theorem GlobalTheory.UTau0.GenTr.toUnit_TK_left (R : Type) [CommRing R] [IsDomain R] : (toUnit (TK R)).left = jK R := by sorry
