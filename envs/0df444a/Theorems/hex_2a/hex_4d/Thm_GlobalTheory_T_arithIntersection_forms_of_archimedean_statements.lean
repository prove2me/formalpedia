-- Prove2me | Theorems.hex_2a.hex_4d.Thm_GlobalTheory_T_arithIntersection_forms_of_archimedean_statements
-- name    : GlobalTheory.T.arithIntersection_forms_of_archimedean_statements
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:51:09.089511+00:00
-- url     : https://prove2.me/theorems/2a4d4922-6726-54d8-b769-2dbfb764837c
-- title:
--   T: arith Intersection forms of archimedean statements
-- statement:
--   The T construction uses the arith Intersection forms of archimedean statements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionFormsOfArchimedeanStatementsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionFormsOfArchimedeanStatementsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ea.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatements
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatementsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithIntersection_forms_of_archimedean_statements : ArchInteg → ArchRecip → GlobalTheory.Published.ArFormExists ∧ GlobalTheory.Published.ArMix ∧ GlobalTheory.Published.HeightProjection := by sorry
