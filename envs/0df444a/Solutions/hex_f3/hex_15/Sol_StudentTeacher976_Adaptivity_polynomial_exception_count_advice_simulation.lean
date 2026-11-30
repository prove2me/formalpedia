-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.polynomial_exception_count_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:07:01.337067+00:00
-- url     : https://prove2.me/submissions/b52eae2b-50e9-4a2d-a51d-ae6093580b45

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_59.hex_81.Thm_StudentTeacher976_Adaptivity_polynomial_exception_oracle_advice_simulation

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ActualQueryClockLength
open QAdvFew.PoQOracle

theorem step_upper (M : OTM) (O : Oracle) (c : M.Cfg) (t : ℕ)
    (hq : c.qh ≤ (t : ℤ)) (hh : c.qhi ≤ (t : ℤ)) :
    (M.step O c).qh ≤ ((t+1 : ℕ) : ℤ) ∧
      (M.step O c).qhi ≤ ((t+1 : ℕ) : ℤ) := by
  unfold OTM.step
  split
  · try dsimp only
    omega
  · split
    · try dsimp only
      omega
    · try dsimp only
      have hm := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
      omega

theorem run_upper (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (M.runCfg O x t).qh ≤ (t : ℤ) ∧ (M.runCfg O x t).qhi ≤ (t : ℤ) := by
  induction t with
  | zero => simp [OTM.runCfg,OTM.init]
  | succ t ih =>
    rw [OTM.runCfg,Function.iterate_succ_apply']
    exact step_upper M O _ t ih.1 ih.2

theorem takeWhile_length_le {α : Type} (f : α → Bool) (l : List α) :
    (l.takeWhile f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp_all

theorem readBits_length {g : ℕ} (tape : ℤ → Fin (g+3)) (hi : ℤ) :
    (OTM.readBits tape hi).length ≤ (hi+1).toNat := by
  unfold OTM.readBits
  calc
    _ ≤ (((List.range (hi+1).toNat).map fun j => OTM.bitOf (tape j)).takeWhile (·.isSome)).length :=
      List.reduceOption_length_le _
    _ ≤ ((List.range (hi+1).toNat).map fun j => OTM.bitOf (tape j)).length := takeWhile_length_le _ _
    _ = (hi+1).toNat := by simp

theorem query_length (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ t+1 := by
  have hu := (run_upper M O x t).2
  exact (readBits_length _ _).trans (by omega)

theorem query_length_before_clock (M : OTM) (O : Oracle) (x : Word)
    (p : Polynomial ℕ) (t : ℕ) (ht : t < p.eval x.length) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ p.eval x.length :=
  (query_length M O x t).trans (by omega)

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
