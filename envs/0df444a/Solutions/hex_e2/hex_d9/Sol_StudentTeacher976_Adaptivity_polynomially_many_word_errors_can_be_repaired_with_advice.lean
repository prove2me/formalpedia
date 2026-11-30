-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.polynomially_many_word_errors_can_be_repaired_with_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:44:58.724163+00:00
-- url     : https://prove2.me/submissions/608e9956-6c89-4581-a98f-e13eef8edba5

import Theorems.hex_7d.hex_34.Thm_StudentTeacher976_Adaptivity_polynomially_sparse_word_functions_have_advice
import Theorems.hex_08.hex_f7.Thm_StudentTeacher976_Adaptivity_sparse_covers_have_length_uniform_advice
import Theorems.hex_b0.hex_fc.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_conditional

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SparseWordRepair
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem repair (i : ℕ) (f g : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c b : Polynomial ℕ)
    (hcount : ∀ n,(C n).length≤c.eval n)
    (hbound : ∀ x,(g x).length≤b.eval x.length)
    (hcorrect : ∀ x,x∉C x.length → g x=f x) : InFPAdvice i g := by
  classical
  let patch := fun x => if x∈C x.length then g x else []
  have hpbound (x : Word) : (patch x).length≤b.eval x.length := by
    by_cases hx : x∈C x.length
    · simpa only [patch,if_pos hx] using hbound x
    · simp [patch,hx]
  have hpsupport (x : Word) (hx : patch x≠[]) : x∈C x.length := by
    by_contra hn
    exact hx (by simp [patch,hn])
  have hp : InFPAdvice i patch := polynomially_sparse_word_functions_have_advice
    patch C c b hcount hpbound hpsupport i
  obtain ⟨E,hE,hEs⟩ := sparse_covers_have_length_uniform_advice {x | x∈C x.length} C c hcount
    (fun x hx => hx)
  have hprogram := advised_oracle_function_conditional i E patch f (hE i) hp hf
  have heq : (fun x => if (E x).headD false then patch x else f x)=g := by
    funext x
    have he : (E x).headD false=true ↔ x∈C x.length := hEs x
    by_cases hx : x∈C x.length
    · have hb := he.mpr hx
      change (if (E x).headD false=true then patch x else f x)=g x
      rw [if_pos hb]
      exact if_pos hx
    · have hb : (E x).headD false≠true := fun h => hx (he.mp h)
      change (if (E x).headD false=true then patch x else f x)=g x
      rw [if_neg hb]
      exact (hcorrect x hx).symm
  rw [heq] at hprogram
  exact hprogram
end StudentTeacher976.Adaptivity.SparseWordRepair
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (f g : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c b : Polynomial ℕ)
    (hcount : ∀ n,(C n).length≤c.eval n)
    (hbound : ∀ x,(g x).length≤b.eval x.length)
    (hcorrect : ∀ x,x∉C x.length → g x=f x) : InFPAdvice i g := SparseWordRepair.repair i f g hf C c b hcount hbound hcorrect
end
