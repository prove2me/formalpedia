-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.polynomial_exception_count_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:58:54.274413+00:00
-- url     : https://prove2.me/submissions/af7e27d5-19de-4d5f-a76f-c72f23684d8e

import Theorems.hex_72.hex_de.Thm_StudentTeacher976_Adaptivity_oracle_query_bit_length_le_elapsed_time
import Theorems.hex_59.hex_81.Thm_StudentTeacher976_Adaptivity_polynomial_exception_oracle_advice_simulation

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ActualQueryClockLength
open QAdvFew.PoQOracle
theorem query_length_before_clock (M : OTM) (O : Oracle) (x : Word)
    (p : Polynomial ℕ) (t : ℕ) (ht : t < p.eval x.length) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ p.eval x.length :=
  (oracle_query_bit_length_le_elapsed_time M O x t).trans ht.le
end StudentTeacher976.Adaptivity.ActualQueryClockLength
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.PolynomialExceptionCountSimulation
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

theorem simulate_on_domain (i : ℕ) (B : Word → Word) (hB : InFPAdvice i B)
    (O : Oracle) (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hexceptions : ∀ x : Word,x∈A → ∀ t : ℕ,t < p.eval x.length →
      let cfg := M.runCfg O x t
      cfg.state=3 →
        (B (tup [x,OTM.readBits cfg.query cfg.qhi])).headD false=O (OTM.readBits cfg.query cfg.qhi) ∨
          OTM.readBits cfg.query cfg.qhi∈C x.length) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by
  let C' : ℕ → List Word := fun n => (C n).filter fun w => w.length ≤ p.eval n
  apply polynomial_exception_oracle_advice_simulation i B hB O M p A C' c p
  · intro n
    exact (List.length_filter_le _ _).trans (hcount n)
  · intro n q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · intro x hx t ht
    dsimp only
    intro hquery
    rcases hexceptions x hx t ht hquery with hcorrect | hmenu
    · exact Or.inl hcorrect
    · right
      exact List.mem_filter.mpr ⟨hmenu,decide_eq_true
        (ActualQueryClockLength.query_length_before_clock M O x p t ht)⟩

end StudentTeacher976.Adaptivity.PolynomialExceptionCountSimulation
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (B : Word → Word) (hB : AdviceComputations.InFPAdvice i B)
    (O : Oracle) (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hexceptions : ∀ x : Word,x∈A → ∀ t : ℕ,t < p.eval x.length →
      let cfg := M.runCfg O x t
      cfg.state=3 →
        (B (tup [x,OTM.readBits cfg.query cfg.qhi])).headD false=O (OTM.readBits cfg.query cfg.qhi) ∨
          OTM.readBits cfg.query cfg.qhi∈C x.length) :
    ∃ D G : Word → Word,AdviceComputations.InFPAdvice i D ∧ AdviceComputations.InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) :=
  PolynomialExceptionCountSimulation.simulate_on_domain i B hB O M p A C c hcount hexceptions
end
