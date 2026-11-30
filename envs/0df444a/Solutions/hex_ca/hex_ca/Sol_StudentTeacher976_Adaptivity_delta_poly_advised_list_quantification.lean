-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.delta_poly_advised_list_quantification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T12:51:59.75039+00:00
-- url     : https://prove2.me/submissions/6e811219-c194-4e21-a6ea-8b80fec20d61

import Theorems.hex_73.hex_24.Thm_StudentTeacher976_Adaptivity_advised_oracle_boolean_batch
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedListQuantification
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem closure (i : ℕ) (L : Language) (hL : L∈DeltaPoly i)
    (A : Word → List Word) (hA : InFPAdvice i (fun x => tup (A x))) :
    {x | ∃ w∈A x,w∈L}∈DeltaPoly i ∧
    {x | ∀ w∈A x,w∈L}∈DeltaPoly i := by
  obtain ⟨D,hD,hDs⟩ := (advice_decision_iff_advised_boolean_function i L).mp hL
  obtain ⟨E,U,hE,hU,hEs⟩ := advised_oracle_boolean_batch i D hD
  constructor
  · apply (advice_decision_iff_advised_boolean_function i _).mpr
    refine ⟨fun x => E (tup (A x)),advised_oracle_function_composition i (fun x => tup (A x)) E hA hE,?_⟩
    intro x
    change (∃ w∈A x,w∈L) ↔ (E (tup (A x))).headD false=true
    rw [(hEs _).1]
    simp only [List.headD_cons,List.any_eq_true]
    constructor
    · rintro ⟨w,hw,hm⟩
      exact ⟨w,hw,(hDs w).mp hm⟩
    · rintro ⟨w,hw,hm⟩
      exact ⟨w,hw,(hDs w).mpr hm⟩
  · apply (advice_decision_iff_advised_boolean_function i _).mpr
    refine ⟨fun x => U (tup (A x)),advised_oracle_function_composition i (fun x => tup (A x)) U hA hU,?_⟩
    intro x
    change (∀ w∈A x,w∈L) ↔ (U (tup (A x))).headD false=true
    rw [(hEs _).2]
    simp only [List.headD_cons,List.all_eq_true]
    constructor
    · intro h w hw
      exact (hDs w).mp (h w hw)
    · intro h w hw
      exact (hDs w).mpr (h w hw)
end StudentTeacher976.Adaptivity.AdvisedListQuantification
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) (hL : L∈DeltaPoly i)
    (A : Word → List Word) (hA : InFPAdvice i (fun x => tup (A x))) :
    {x | ∃ w∈A x,w∈L}∈DeltaPoly i ∧
    {x | ∀ w∈A x,w∈L}∈DeltaPoly i := AdvisedListQuantification.closure i L hL A hA
end
