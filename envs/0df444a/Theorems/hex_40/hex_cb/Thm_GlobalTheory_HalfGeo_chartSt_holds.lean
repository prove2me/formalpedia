-- Prove2me | Theorems.hex_40.hex_cb.Thm_GlobalTheory_HalfGeo_chartSt_holds
-- name    : GlobalTheory.HalfGeo.chartSt_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:46:39.996348+00:00
-- url     : https://prove2.me/theorems/40cbe7f7-0c57-5fc2-b3f9-39d7c84d664b
-- title:
--   Half Geo: chart St holds
-- statement:
--   The Half Geo construction uses the chart St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartResult.lean#L20-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartResult.lean#L20-L76

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_50.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameCoverTangentCompat
import Definitions.hex_23.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResult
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HalfGeo GlobalTheory.HtGen.CoverChart GlobalTheory.LineNorm.Chart GlobalTheory.LieMet

theorem GlobalTheory.HalfGeo.chartSt_holds : ChartSt := by sorry
