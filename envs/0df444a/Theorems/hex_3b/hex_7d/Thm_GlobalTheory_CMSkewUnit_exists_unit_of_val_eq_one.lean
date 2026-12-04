-- Prove2me | Theorems.hex_3b.hex_7d.Thm_GlobalTheory_CMSkewUnit_exists_unit_of_val_eq_one
-- name    : GlobalTheory.CMSkewUnit.exists_unit_of_val_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:12:53.776475+00:00
-- url     : https://prove2.me/theorems/3b7d97af-1179-5cff-bc7f-e3fe9b232752
-- title:
--   CMSkew Unit: exists unit of val eq one
-- statement:
--   The CMSkew Unit construction uses the exists unit of val eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCmSkewElementUnitAtFinitePlace.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCmSkewElementUnitAtFinitePlace.lean#L38-L48

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCmSkewElementUnitAtFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CMSkewUnit

theorem GlobalTheory.CMSkewUnit.exists_unit_of_val_eq_one {F : Type} [Field F] [NumberField F] {v : Pl F} {x : Fv F v} (hx : Valued.v x = 1) :
    ∃ u : (v.adicCompletionIntegers F)ˣ, ((u : v.adicCompletionIntegers F) : Fv F v) = x := by sorry
