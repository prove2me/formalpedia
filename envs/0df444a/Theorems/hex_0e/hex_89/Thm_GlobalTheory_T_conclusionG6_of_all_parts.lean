-- Prove2me | Theorems.hex_0e.hex_89.Thm_GlobalTheory_T_conclusionG6_of_all_parts
-- name    : GlobalTheory.T.conclusionG6_of_all_parts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:57.200135+00:00
-- url     : https://prove2.me/theorems/0e894992-3a16-5caf-9426-4f3248fe5ffa
-- title:
--   T: conclusion G6 of all parts
-- statement:
--   The T construction uses the conclusion G6 of all parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrvG6OfAllPartsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrvG6OfAllPartsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG6OfAllParts
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_3b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAllPartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conclusionG6_of_all_parts : CentredStringDecomposition → PurityStringWeight → HeckeCharEqOfLAdicRealisation → MuChar → EigenCharTwist → ResCount → Numerics → Rest → ∀ D : D7, SumRepresentations.admitted D → RbEx D → SumRepresentations.ConclusionG6 D := by sorry
