-- Prove2me | Theorems.hex_2f.hex_9b.Thm_GlobalTheory_T_basic_models_of_functoriality
-- name    : GlobalTheory.T.basic_models_of_functoriality
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:45:14.023164+00:00
-- url     : https://prove2.me/theorems/2f9b3869-cd96-5180-88e1-e9d51bdacec1
-- title:
--   T: basic models of functoriality
-- statement:
--   The T construction uses the basic models of functoriality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BasicModelsOfFunctorialityStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BasicModelsOfFunctorialityStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BasicModelsOfFunctoriality
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BasicModelsOfFunctorialityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.basic_models_of_functoriality : GlobalTheory.FunPr.Hypotheses₂ → CoreModels := by sorry
