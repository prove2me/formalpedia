-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.isTest2J_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:14:44.457117+00:00
-- url     : https://prove2.me/submissions/44eac394-5ab1-4d1c-afe7-dd72ec5c9e09

import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Theorems.hex_88.hex_4c.Thm_PositivityTheory_Rg_BcB_CG_isTest2J_zero
import Theorems.hex_f0.hex_56.Thm_PositivityTheory_Rg_BcB_CG_isTest2J_add
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PSumH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution {ι : Type*} (s : Finset ι) {φ : ι → GA E a × GA E b → ℂ} {r : ℝ}
    (h : ∀ i ∈ s, IsTest2J (φ i) r) : IsTest2J (∑ i ∈ s, φ i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isTest2J_zero r
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isTest2J_add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end PositivityTheory.Rg.BcB.CG
