-- Prove2me | solution 1 for Light.Compiler.steps_setVar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:36:12.318283+00:00
-- url     : https://prove2.me/submissions/fa58effe-5050-4240-8a4b-6c4255c446b2

import Definitions.hex_4a.hex_f7.Def_Submission_ThreeSumApsp_Lang_Compiler_StatementCode
import Definitions.hex_59.hex_99.Def_Submission_ThreeSumApsp_Lang_Compiler_Cells
import Theorems.hex_0d.hex_72.Thm_Light_Compiler_scratch_subset_writable
import Theorems.hex_81.hex_79.Thm_Light_Compiler_cStack_sub
import Theorems.hex_21.hex_28.Thm_Light_Compiler_Sizes_inRange_stack
import Theorems.hex_23.hex_f2.Thm_Light_Compiler_Rel_of_agreeOutside
import Theorems.hex_df.hex_02.Thm_Light_Compiler_Rel_same
import Theorems.hex_3b.hex_11.Thm_Light_Compiler_Framed_same
import Theorems.hex_3c.hex_b9.Thm_ThreeSumApsp_WordRam_AgreeOutside_mono
import Theorems.hex_a4.hex_39.Thm_ThreeSumApsp_WordRam_AgreeOutside_refl
import Theorems.hex_ca.hex_48.Thm_ThreeSumApsp_WordRam_AgreeOutside_trans
import Theorems.hex_8f.hex_af.Thm_ThreeSumApsp_WordRam_AgreeOutside_update
import Theorems.hex_60.hex_61.Thm_ThreeSumApsp_WordRam_CodeAt_tail
import Theorems.hex_79.hex_46.Thm_ThreeSumApsp_WordRam_Steps_refl
import Theorems.hex_00.hex_d9.Thm_ThreeSumApsp_WordRam_Steps_trans
import Theorems.hex_17.hex_04.Thm_ThreeSumApsp_WordRam_WritesIn_mono
import Theorems.hex_f8.hex_06.Thm_ThreeSumApsp_WordRam_effects_cons
import Theorems.hex_41.hex_fd.Thm_ThreeSumApsp_WordRam_effects_nil
import Theorems.hex_a4.hex_39.Thm_ThreeSumApsp_WordRam_steps_store
import Theorems.hex_e1.hex_50.Thm_ThreeSumApsp_WordRam_steps_sub
attribute [local simp] ThreeSumApsp.WordRam.effects_cons
attribute [local simp] ThreeSumApsp.WordRam.effects_nil
section
open ThreeSumApsp.WordRam
namespace Light.Compiler
open EndStatement (Instr)
variable {W : ℕ} {Z : Sizes W} {F : ℕ}
section Rel
variable {σ σ' : State} {q q' : ℕ} {m m' : ℤ → BitVec W}
private theorem Rel.setLoc (R : Rel Z σ q m) (hq : 1 ≤ q) (x : ℕ) (v : ℤ) :
    Rel Z { σ with loc := Function.update σ.loc x v } q (Function.update m (cStack (q + x)) (wd W v)) :=
  by
  refine
    R.of_agreeOutside ((AgreeOutside.refl {cStack (q + x)} m).update rfl _)
      (by
        (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
                _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff, _root_.Set.mem_ofPred_eq,
                _root_.Light.Compiler.mem_temps_iff, _root_.Light.Compiler.mem_stack_iff,
                _root_.Light.Compiler.mem_pool_iff, _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE, _root_.Light.Compiler.cZERO,
                _root_.Light.Compiler.cNEG, _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR, _root_.Light.Compiler.cNFP,
                _root_.Light.Compiler.cD, _root_.Light.Compiler.cT, _root_.Light.Compiler.cPool,
                _root_.Light.Compiler.cStack, _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or,
                _root_.or_true, _root_.false_or, _root_.or_false] <;> intros <;> omega))
      (by
        ((repeat
              (first
                | rw [_root_.Function.update_self]
                |
                  rw [_root_.Function.update_of_ne
                      (by
                        (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
                                _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable,
                                _root_.Light.Compiler.MainFrame, _root_.Set.mem_union, _root_.Set.mem_insert_iff,
                                _root_.Set.mem_singleton_iff, _root_.Set.mem_ofPred_eq,
                                _root_.Light.Compiler.mem_temps_iff, _root_.Light.Compiler.mem_stack_iff,
                                _root_.Light.Compiler.mem_pool_iff, _root_.Light.Compiler.cARG1,
                                _root_.Light.Compiler.cARG2, _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE,
                                _root_.Light.Compiler.cZERO, _root_.Light.Compiler.cNEG, _root_.Light.Compiler.cFP,
                                _root_.Light.Compiler.cADDR, _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR,
                                _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD, _root_.Light.Compiler.cT,
                                _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
                                _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true,
                                _root_.false_or, _root_.or_false] <;> intros <;> omega))]));
          exact R.fp))
      (fun y hy => ?_) fun a ha => by
      ((repeat
            (first
              | rw [_root_.Function.update_self]
              |
                rw [_root_.Function.update_of_ne
                    (by
                      (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
                              _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable,
                              _root_.Light.Compiler.MainFrame, _root_.Set.mem_union, _root_.Set.mem_insert_iff,
                              _root_.Set.mem_singleton_iff, _root_.Set.mem_ofPred_eq,
                              _root_.Light.Compiler.mem_temps_iff, _root_.Light.Compiler.mem_stack_iff,
                              _root_.Light.Compiler.mem_pool_iff, _root_.Light.Compiler.cARG1,
                              _root_.Light.Compiler.cARG2, _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE,
                              _root_.Light.Compiler.cZERO, _root_.Light.Compiler.cNEG, _root_.Light.Compiler.cFP,
                              _root_.Light.Compiler.cADDR, _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR,
                              _root_.Light.Compiler.cNFP, _root_.Light.Compiler.cD, _root_.Light.Compiler.cT,
                              _root_.Light.Compiler.cPool, _root_.Light.Compiler.cStack,
                              _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or, _root_.or_true,
                              _root_.false_or, _root_.or_false] <;> intros <;> omega))]));
        exact R.mem a ha)
  obtain rfl | hxy := eq_or_ne y x
  · simp
  · rw [Function.update_of_ne
        (by
          (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
                  _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                  _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
                  _root_.Set.mem_ofPred_eq, _root_.Light.Compiler.mem_temps_iff, _root_.Light.Compiler.mem_stack_iff,
                  _root_.Light.Compiler.mem_pool_iff, _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                  _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE, _root_.Light.Compiler.cZERO,
                  _root_.Light.Compiler.cNEG, _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                  _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR, _root_.Light.Compiler.cNFP,
                  _root_.Light.Compiler.cD, _root_.Light.Compiler.cT, _root_.Light.Compiler.cPool,
                  _root_.Light.Compiler.cStack, _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or,
                  _root_.or_true, _root_.false_or, _root_.or_false] <;> intros <;> omega))]
    exact (R.loc y hy).trans (by simp [hxy])
end Rel
section code
variable {σ : State} {q pos : ℕ} {m m' : ℤ → BitVec W} {code rest : List Instr}
end code
end Light.Compiler
set_option autoImplicit false
section
open ThreeSumApsp.WordRam
open Light Light.Compiler
open EndStatement (Instr)
variable {W : ℕ} {Z : Sizes W} {F : ℕ}
variable {σ : State} {q pos : ℕ} {m m' : ℤ → BitVec W} {code rest : List Instr}
namespace Light.Compiler
theorem _root_.solution {x : ℕ} {c v : ℤ} (I : Framed Z σ q m) (hx : x < Z.F)
    (hcode : CodeAt code pos (.sub cADDR cFP (cPool (2 * x)) :: .store cADDR c :: rest)) (hc : m c = wd W v)
    (hne : c ≠ cADDR) :
    ∃ m',
      Steps code 2 ⟨pos, m⟩ ⟨pos + 2, m'⟩ ∧
        Rel Z { σ with loc := Function.update σ.loc x v } q m' ∧ AgreeOutside (Writable Z q) m m' :=
  by
  have hN := Z.offsets_le
  have hQ := I.high
  have run₁ := steps_sub (i := cADDR) hcode I.rel.fp (I.rel.pool (2 * x) (by omega))
  rw [cStack_sub] at run₁
  have A₁ :=
    (AgreeOutside.refl (Scratch Z.F) m).update (a := cADDR)
      (by
        (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
                _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff, _root_.Set.mem_ofPred_eq,
                _root_.Light.Compiler.mem_temps_iff, _root_.Light.Compiler.mem_stack_iff,
                _root_.Light.Compiler.mem_pool_iff, _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE, _root_.Light.Compiler.cZERO,
                _root_.Light.Compiler.cNEG, _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR, _root_.Light.Compiler.cNFP,
                _root_.Light.Compiler.cD, _root_.Light.Compiler.cT, _root_.Light.Compiler.cPool,
                _root_.Light.Compiler.cStack, _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or,
                _root_.or_true, _root_.false_or, _root_.or_false] <;> intros <;> omega))
      (wd W (cStack (q + x)))
        -- the cell at ADDR := c
        
  have run₂ := run₁.trans (steps_store hcode.tail (Function.update_self _ _ _) (Z.inRange_stack (by omega)))
  rw [Function.update_of_ne hne, hc] at run₂
  exact
    ⟨_, run₂, (I.rel.same A₁).setLoc I.low x v,
      (A₁.mono scratch_subset_writable).update
        (by
          (simp only [_root_.Set.subset_def, _root_.Set.mem_compl_iff, _root_.Light.Compiler.Constants,
                  _root_.Light.Compiler.Scratch, _root_.Light.Compiler.Writable, _root_.Light.Compiler.MainFrame,
                  _root_.Set.mem_union, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
                  _root_.Set.mem_ofPred_eq, _root_.Light.Compiler.mem_temps_iff, _root_.Light.Compiler.mem_stack_iff,
                  _root_.Light.Compiler.mem_pool_iff, _root_.Light.Compiler.cARG1, _root_.Light.Compiler.cARG2,
                  _root_.Light.Compiler.cRESULT, _root_.Light.Compiler.cONE, _root_.Light.Compiler.cZERO,
                  _root_.Light.Compiler.cNEG, _root_.Light.Compiler.cFP, _root_.Light.Compiler.cADDR,
                  _root_.Light.Compiler.cRET, _root_.Light.Compiler.cRR, _root_.Light.Compiler.cNFP,
                  _root_.Light.Compiler.cD, _root_.Light.Compiler.cT, _root_.Light.Compiler.cPool,
                  _root_.Light.Compiler.cStack, _root_.Light.Compiler.mainFrame, _root_.ne_eq, _root_.true_or,
                  _root_.or_true, _root_.false_or, _root_.or_false] <;> intros <;> omega))
        _⟩
end Light.Compiler
