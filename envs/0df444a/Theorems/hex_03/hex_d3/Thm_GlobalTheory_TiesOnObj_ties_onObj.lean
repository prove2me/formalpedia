-- Prove2me | Theorems.hex_03.hex_d3.Thm_GlobalTheory_TiesOnObj_ties_onObj
-- name    : GlobalTheory.TiesOnObj.ties_onObj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:03:38.713174+00:00
-- url     : https://prove2.me/theorems/03d365d9-e1e7-595f-82da-dc86a1b90e55
-- title:
--   Ties On Obj: ties on Obj
-- statement:
--   The Ties On Obj construction uses the ties on Obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeAndArithmeticCompatibility.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeAndArithmeticCompatibility.lean#L15-L20

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDegreeOfPrintsStatement
import Definitions.hex_e5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeAsIntegralStatement
import Definitions.hex_a8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSelfIntersectionFormulaStatement
import Definitions.hex_dc.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveIffPlurisubharmonicStatement
import Definitions.hex_a7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeOfPrintsStatement
import Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeAndArithmeticCompatibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.TiesOnObj

theorem GlobalTheory.TiesOnObj.ties_onObj : Hypotheses2 → HypothesesH → OnObj fun _ _ A T _ _ => TieDeg T ∧ TieM T A ∧ TieAr A := by sorry
