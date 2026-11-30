-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.finite_function_table_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:01:32.069232+00:00
-- url     : https://prove2.me/submissions/166fc593-eedf-4d7b-96d6-0dc48f084e7c

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteFunctionTable
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem table (f : Word → Word) (S : Finset Word) :
    ComputableTidilyInPolyTime (fun x => if x∈S then f x else []) encBits encBits := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty,if_false] using
      (ComputableTidilyInPolyTime.const ([] : Word) :
        ComputableTidilyInPolyTime (fun _ : Word => []) encBits encBits)
  | @insert a S ha ih =>
    have h : (fun x : Word => if x∈insert a S then f x else []) =
        (fun x : Word => if x=a then f a else if x∈S then f x else []) := by
      funext x
      by_cases he : x=a
      · subst x
        simp
      · simp [Finset.mem_insert,he]
    rw [h]
    apply ComputableTidilyInPolyTime.ite_decide
    · exact ComputableTidilyInPolyTime.id'.decide_eq' (ComputableTidilyInPolyTime.const a)
    · exact ComputableTidilyInPolyTime.const (f a)
    · exact ih
end StudentTeacher976.Adaptivity.FiniteFunctionTable
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
theorem solution (f : Word → Word) (S : Finset Word) :
    ComputableTidilyInPolyTime (fun x => if x∈S then f x else []) encBits encBits := FiniteFunctionTable.table f S
end
