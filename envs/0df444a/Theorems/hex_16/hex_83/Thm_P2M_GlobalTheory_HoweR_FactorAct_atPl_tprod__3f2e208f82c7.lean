-- Prove2me | Theorems.hex_16.hex_83.Thm_P2M_GlobalTheory_HoweR_FactorAct_atPl_tprod__3f2e208f82c7
-- name    : P2M_GlobalTheory_HoweR_FactorAct_atPl_tprod__3f2e208f82c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:10:05.413283+00:00
-- url     : https://prove2.me/theorems/16831d89-38bd-5a21-87fd-e1c3b200b734
-- title:
--   P2 M Global Theory Howe R Factor Act at Pl tprod  3f2e208f82c7: P2 M Global Theory Howe R Factor Act at Pl tprod  3f2e208f82c7
-- statement:
--   The P2 M Global Theory Howe R Factor Act at Pl tprod  3f2e208f82c7 construction uses the P2 M Global Theory Howe R Factor Act at Pl tprod  3f2e208f82c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L14-L21

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute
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
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.FactorAct
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

theorem P2M_GlobalTheory_HoweR_FactorAct_atPl_tprod__3f2e208f82c7 (w : T) (L : Module.End ℂ (V w)) (f : ∀ i, V i) :
    atPl w L (PiTensorProduct.tprod ℂ f) = PiTensorProduct.tprod ℂ (Function.update f w (L (f w))) := by sorry

alias «GlobalTheory».«HoweR».«FactorAct».«atPl_tprod'» := P2M_GlobalTheory_HoweR_FactorAct_atPl_tprod__3f2e208f82c7
