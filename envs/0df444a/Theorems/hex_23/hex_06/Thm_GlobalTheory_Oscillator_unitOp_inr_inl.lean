-- Prove2me | Theorems.hex_23.hex_06.Thm_GlobalTheory_Oscillator_unitOp_inr_inl
-- name    : GlobalTheory.Oscillator.unitOp_inr_inl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:08:37.40885+00:00
-- url     : https://prove2.me/theorems/230699aa-19ad-518f-8d56-15da0b09674f
-- title:
--   Oscillator: unit Op inr inl
-- statement:
--   The Oscillator construction uses the unit Op inr inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L55-L57

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Formalism.BasicNotions.TH MvPolynomial GlobalTheory.FockAlg
open scoped Matrix
open GlobalTheory.Oscillator
variable {P Q : ℕ}

theorem GlobalTheory.Oscillator.unitOp_inr_inl (i : Fin Q) (j : Fin P) (f : OscPol P Q) :
    unitOp (.inr i) (.inl j) f = -pderiv (.inr i) (pderiv (.inl j) f) := by sorry
