-- Prove2me | Theorems.hex_1a.hex_15.Thm_GlobalTheory_UnramIntIndex_le_exp_neg_one_of_lt_one
-- name    : GlobalTheory.UnramIntIndex.le_exp_neg_one_of_lt_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:20.251485+00:00
-- url     : https://prove2.me/theorems/1a152b06-0665-5cd6-a194-fbf5cb438d8d
-- title:
--   Unram Int Index: le exp neg one of lt one
-- statement:
--   The Unram Int Index construction uses the le exp neg one of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexUniformizerPowMulIntegersEqSqPow.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexUniformizerPowMulIntegersEqSqPow.lean#L14-L23

import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntMat
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexUniformizerPowMulIntegersEqSqPow
import Theorems.hex_a1.hex_84.Thm_GlobalTheory_UnramCompletion_le_exp_neg_one_of_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnramIntIndex

theorem GlobalTheory.UnramIntIndex.le_exp_neg_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (ha : a < 1) :
    a ≤ ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by sorry
