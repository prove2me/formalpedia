-- Prove2me | Theorems.hex_1a.hex_2d.Thm_GlobalTheory_FibreCrit_spMap_algebraMap_apply
-- name    : GlobalTheory.FibreCrit.spMap_algebraMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:13:02.832567+00:00
-- url     : https://prove2.me/theorems/1a2df33f-d289-5261-b7b9-44f4265e6db9
-- title:
--   Fibre Crit: sp Map algebra Map apply
-- statement:
--   The Fibre Crit construction uses the sp Map algebra Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFibreCorrespondenceOfIsFiniteFirst.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFibreCorrespondenceOfIsFiniteFirst.lean#L24-L29

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_c3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFibreCorrespondenceOfIsFiniteFirst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.FibreCrit

theorem GlobalTheory.FibreCrit.spMap_algebraMap_apply (V K : Type) [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] (p : Sp K) : spMap (algebraMap V K) p = (⊥ : PrimeSpectrum V) := by sorry
