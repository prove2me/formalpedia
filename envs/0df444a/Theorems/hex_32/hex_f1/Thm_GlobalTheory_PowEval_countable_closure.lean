-- Prove2me | Theorems.hex_32.hex_f1.Thm_GlobalTheory_PowEval_countable_closure
-- name    : GlobalTheory.PowEval.countable_closure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:34:08.43578+00:00
-- url     : https://prove2.me/theorems/32f1c872-a210-5e5f-9c3a-459a3b346b17
-- title:
--   Pow Eval: countable closure
-- statement:
--   The Pow Eval construction uses the countable closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPuncturedDiscInjectiveEvalAtPoint.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPuncturedDiscInjectiveEvalAtPoint.lean#L65-L75

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsForallNeZeroOfCountableAnalytic
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPuncturedDiscInjectiveEvalAtPoint
import Theorems.hex_2a.hex_99.Thm_GlobalTheory_PolCountableDescent_countable_closure
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowEval

theorem GlobalTheory.PowEval.countable_closure {A : Type} [CommRing A] (S : Set A) (hS : S.Countable) :
    Countable (Subring.closure S) := by sorry
