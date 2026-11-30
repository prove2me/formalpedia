-- Prove2me | solution 1 for Light.Compiler.codeAt_bodiesCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:14:14.373596+00:00
-- url     : https://prove2.me/submissions/1412206d-6dc6-4bd7-be2a-86c4efafe727

import Definitions.hex_c7.hex_1b.Def_Submission_ThreeSumApsp_Lang_Compiler_Dispatcher
import Definitions.hex_a8.hex_50.Def_Submission_ThreeSumApsp_Lang_Compiler_ProgramCode
import Theorems.hex_49.hex_06.Thm_Light_Compiler_size_mainStmt
import Theorems.hex_1d.hex_81.Thm_Light_Compiler_length_compileStmt
import Theorems.hex_6a.hex_1b.Thm_ThreeSumApsp_WordRam_CodeAt_cast_pos
import Theorems.hex_fd.hex_f0.Thm_ThreeSumApsp_WordRam_CodeAt_left
import Theorems.hex_1e.hex_0d.Thm_ThreeSumApsp_WordRam_CodeAt_right
import Theorems.hex_71.hex_b8.Thm_ThreeSumApsp_WordRam_Steps_cast_pos
import Theorems.hex_86.hex_37.Thm_ThreeSumApsp_WordRam_codeAt_self
import Theorems.hex_f8.hex_06.Thm_ThreeSumApsp_WordRam_effects_cons
import Theorems.hex_41.hex_fd.Thm_ThreeSumApsp_WordRam_effects_nil
attribute [local simp] ThreeSumApsp.WordRam.effects_cons
attribute [local simp] ThreeSumApsp.WordRam.effects_nil


section
open ThreeSumApsp.WordRam
namespace Light.Compiler
open EndStatement (Instr)
private theorem length_tailCode (dec : Bool) (pos : ℕ) :
    (tailCode dec pos).length = if dec then 5 else 2 := by
  cases dec <;> rfl
section parts
variable (P : Program) (p0 : ℕ) (dec : Bool)
private theorem length_through_mainCode :
    (headCode P dec ++ mainCode P p0 dec).length = firstBody (frameSize P) dec := by
  simp only [headCode, headStraight, mainCode, List.length_append, length_compileStmt,
    size_mainStmt, length_tailCode, firstBody, tailPos, mainPos, codeLayout, List.length_cons,
    List.length_nil]
  omega
end parts
end Light.Compiler
set_option autoImplicit false
section
open ThreeSumApsp.WordRam
open Light Light.Compiler
open EndStatement (Instr)
variable (P : Program) (p0 : ℕ) (dec : Bool)
namespace Light.Compiler
theorem _root_.solution :
    CodeAt (compileProgram P p0 dec) (firstBody (frameSize P) dec)
      (bodiesCode (codeLayout P dec) P (firstBody (frameSize P) dec)) :=
  (codeAt_self _).left.left.right.cast_pos (by rw [length_through_mainCode, Nat.zero_add])
end Light.Compiler
