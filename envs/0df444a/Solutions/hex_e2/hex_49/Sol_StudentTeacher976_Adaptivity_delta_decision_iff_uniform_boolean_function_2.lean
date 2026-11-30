-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.delta_decision_iff_uniform_boolean_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:42:47.549565+00:00
-- url     : https://prove2.me/submissions/5206cb61-7190-4b43-87e9-7f8487da9b96

import Theorems.hex_a8.hex_15.Thm_StudentTeacher976_Adaptivity_inFP_iff_result_aligned_oracle_program
import Theorems.hex_c9.hex_e4.Thm_StudentTeacher976_Adaptivity_clocked_oracle_readouts_inFP

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformDecisionViaPrograms
open QAdvFew.PoQOracle

private theorem bit_spec (o : Option Bool) : o.getD false=true ↔ o=some true := by
  cases o with
  | none => simp
  | some b => cases b <;> simp

theorem characterization (i : ℕ) (L : Language) :
    L∈Delta i ↔ ∃ F : Word → Word,InFP i F ∧
      ∀ x,x∈L ↔ (F x).headD false=true := by
  constructor
  · rintro ⟨O,M,p,hO,htotal,hL⟩
    let F := fun x => [(M.result O x (p.eval x.length)).getD false]
    refine ⟨F,(clocked_oracle_readouts_inFP i O hO M p).1,?_⟩
    intro x
    simpa only [F,List.headD_cons,bit_spec] using hL x
  · rintro ⟨F,hF,hL⟩
    obtain ⟨O,M,p,hO,hM⟩ := (inFP_iff_result_aligned_oracle_program i F).mp hF
    refine ⟨O,M,p,hO,?_,?_⟩
    · intro x
      rw [(hM x).1]
      rfl
    · intro x
      rw [(hM x).1]
      simpa only [Option.some.injEq] using hL x
end StudentTeacher976.Adaptivity.UniformDecisionViaPrograms
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) :
     L ∈ Delta i ↔ ∃ F : Word → Word, InFP i F ∧ ∀ x, x∈L ↔ (F x).headD false=true := UniformDecisionViaPrograms.characterization i L
end
