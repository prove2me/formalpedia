-- Prove2me | Theorems.hex_11.hex_5a.Thm_GlobalTheory_TwistValBound_vw_mul
-- name    : GlobalTheory.TwistValBound.vw_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:18:31.60648+00:00
-- url     : https://prove2.me/theorems/115a3f6f-ca31-58ee-9dd5-cfabe329e4f7
-- title:
--   Twist Val Bound: vw mul
-- statement:
--   The Twist Val Bound construction uses the vw mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueValuationLeDivSq.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueValuationLeDivSq.lean#L169-L173

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueValuationLeDivSq
import Theorems.hex_03.hex_f9.Thm_Formalism_DivisionValues_ReductionFirst_vw_mul
import Theorems.hex_69.hex_b3.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_mul
import Theorems.hex_2a.hex_64.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_vw_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TwistValBound

theorem GlobalTheory.TwistValBound.vw_mul {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (x y : K) (hx : x ≠ 0)
    (hy : y ≠ 0) : Formalism.DivisionValues.vw w (x * y) = Formalism.DivisionValues.vw w x + Formalism.DivisionValues.vw w y := by sorry
