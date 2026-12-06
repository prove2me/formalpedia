-- Prove2me | Theorems.hex_29.hex_98.Thm_GlobalTheory_KerConjMean_exists_avg
-- name    : GlobalTheory.KerConjMean.exists_avg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:05:50.930614+00:00
-- url     : https://prove2.me/theorems/2998eef9-58f2-590e-82c7-706ffe8e81e1
-- title:
--   Ker Conj Mean: exists avg
-- statement:
--   The Ker Conj Mean construction uses the exists avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteTopOfDictionaryDepth.lean#L56-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteTopOfDictionaryDepth.lean#L56-L77

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_85.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMeanLogAreaLogThetaNormLe
import Definitions.hex_2e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingsCurveFieldAboveFiniteNonemptyStatement
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalEqualSignKernelsLargeConstantsStatement
import Definitions.hex_7f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTopBoundOfInputsStatement
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteTopOfDictionaryDepth
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
open GlobalTheory GlobalTheory.KerConjMean

theorem GlobalTheory.KerConjMean.exists_avg {α : Type} (S : Set α) (hS : S.Finite) (hne : S.Nonempty) (a0 nD Gd : ℝ) (h1 h2 : α → ℝ) :
    (∃ ρ ∈ S, a0 + nD * h1 ρ + Gd * h2 ρ ≤
      a0 + nD * ((∑ᶠ ρ ∈ S, h1 ρ) / Nat.card S) + Gd * ((∑ᶠ ρ ∈ S, h2 ρ) / Nat.card S)) ∧
    (∃ ρ ∈ S, a0 + nD * ((∑ᶠ ρ ∈ S, h1 ρ) / Nat.card S) + Gd * ((∑ᶠ ρ ∈ S, h2 ρ) / Nat.card S) ≤
      a0 + nD * h1 ρ + Gd * h2 ρ) := by sorry
