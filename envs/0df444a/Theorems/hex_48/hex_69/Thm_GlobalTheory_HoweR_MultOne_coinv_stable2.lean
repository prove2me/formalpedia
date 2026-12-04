-- Prove2me | Theorems.hex_48.hex_69.Thm_GlobalTheory_HoweR_MultOne_coinv_stable2
-- name    : GlobalTheory.HoweR.MultOne.coinv_stable2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:21:26.01259+00:00
-- url     : https://prove2.me/theorems/48695232-6659-5a1e-8204-183e77b9e45e
-- title:
--   Mult One: coinv stable2
-- statement:
--   The Mult One construction uses the coinv stable2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariants.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariants.lean#L18-L27

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_c2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFockJointHarmonicsHighestWeightOfShape
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_78.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR MvPolynomial GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.MultOne
variable {P Q R S : ℕ}

theorem GlobalTheory.HoweR.MultOne.coinv_stable2 (x : ℂ) (Y : Mat R S) {v : Pol P Q R S} (hv : v ∈ coinv P Q R S x) :
    fockAct2 P Q R S Y v ∈ coinv P Q R S x := by sorry
