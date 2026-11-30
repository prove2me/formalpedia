-- Prove2me | solution 1 for exact_expected_query_frontier_for_fixed_weight_recovery
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:27:29.149777+00:00
-- url     : https://prove2.me/submissions/f0a20f25-7553-4434-a96a-dea724faf0b3

import Definitions.hex_a7.hex_b6.Def_B66P0201
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TwoClassRecovery

private theorem gSymm (k l : ℕ) : guessRate k l=guessRate l k := by
  unfold guessRate
  rw [Nat.add_comm l k,Nat.choose_symm_add]

private theorem qSymm (k l : ℕ) : fullCost k l=fullCost l k := by unfold fullCost; ring
private theorem rSymm (k l : ℕ) : slope k l=slope l k := by simp only [slope]; rw [gSymm k l,qSymm k l]

private theorem chooseLower (k l : ℕ) : k+l+2≤(k+l+2).choose (k+1) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | zero => simpa [Nat.add_assoc] using (show k+1+2≤(k+1+2).choose (k+1+1) by
        rw [show k+1+2=k+1+1+1 by omega,Nat.choose_succ_self_right])
    | succ l =>
      have h₁ := ih (l+1)
      have h₂ : 1≤(k+(l+1)+2).choose (k+1+1) := Nat.choose_pos (by omega)
      rw [show k+1+(l+1)+2=(k+(l+1)+2)+1 by omega,Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega

private theorem rateRange (k l : ℕ) : 0≤guessRate k l ∧ guessRate k l≤1 := by
  have h : 1≤((k+l).choose k : ℝ) := by exact_mod_cast (Nat.choose_pos (show k≤k+l by omega))
  refine ⟨by unfold guessRate; positivity,?_⟩
  unfold guessRate
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

private theorem rateBound (k l : ℕ) (hk : 0<k) (hl : 0<l) : guessRate k l*((k:ℝ)+l)≤1 := by
  have b : k+l≤(k+l).choose k := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    simpa only [Nat.succ_eq_add_one,show a+1+(z+1)=a+z+2 by omega] using chooseLower a z
  have p : 0 < ((k+l).choose k : ℝ) := by exact_mod_cast (Nat.choose_pos (show k≤k+l by omega))
  have h : (k:ℝ)+l≤((k+l).choose k : ℝ) := by exact_mod_cast b
  simpa [guessRate,div_eq_mul_inv,mul_comm] using (div_le_iff₀ p).mpr (by simpa using h)

private theorem fullPos (k l : ℕ) (hk : 0<k) (hl : 0<l) : 0<fullCost k l := by
  have e : fullCost k l = (k:ℝ)*(l:ℝ)*(1/((k:ℝ)+1)+1/((l:ℝ)+1)) := by
    unfold fullCost; field_simp <;> ring
  rw [e]
  positivity

private theorem fullUpper (k l : ℕ) (hk : 0<k) (hl : 0<l) : fullCost k l≤(k:ℝ)+l-1 := by
  have b : (1:ℝ)≤(k:ℝ)/(l+1)+(l:ℝ)/(k+1) := by
    have p : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hk
    have q : (1:ℝ)≤(l:ℝ) := by exact_mod_cast hl
    have pq := mul_le_mul p q (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(k:ℝ))
    field_simp
    nlinarith [sq_nonneg ((k:ℝ)-l)]
  unfold fullCost
  linarith

private theorem rateNext (k l : ℕ) :
    guessRate (k+1) l=guessRate k l*((k:ℝ)+1)/((k:ℝ)+l+1) := by
  rw [gSymm (k+1) l,gSymm k l]
  unfold guessRate
  have h := Nat.choose_mul_succ_eq (k+l) l
  rw [show k+l+1-l=k+1 by omega,show k+l+1=l+(k+1) by omega,Nat.add_comm k l] at h
  have c : 0 < ((l+k).choose l : ℝ) := by exact_mod_cast (Nat.choose_pos (show l≤l+k by omega))
  have d : 0 < ((l+(k+1)).choose l : ℝ) := by exact_mod_cast (Nat.choose_pos (show l≤l+(k+1) by omega))
  have e : ((l+k).choose l : ℝ)*((k:ℝ)+l+1) = ((l+(k+1)).choose l : ℝ)*((k:ℝ)+1) := by
    exact_mod_cast (show (l+k).choose l * (k+l+1) = (l+(k+1)).choose l*(k+1) by
      simpa only [show k+l+1=l+(k+1) by omega] using h)
  field_simp
  linarith

private theorem costNext (k l : ℕ) : (l:ℝ)/(l+1)≤fullCost (k+1) l-fullCost k l := by
  unfold fullCost
  push_cast
  have j : (l:ℝ)/((k:ℝ)+1+1)≤(l:ℝ)/((k:ℝ)+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  rw [show (l:ℝ)/((l:ℝ)+1)=1-1/((l:ℝ)+1) by field_simp <;> ring]
  rw [add_div]
  linarith

private theorem slopeNext (k l : ℕ) (hk : 0<k) (hl : 0<l) : slope (k+1) l≤slope k l := by
  have q0 := fullPos k l hk hl
  have q1 := fullPos (k+1) l (by omega) hl
  have hnr := (rateRange k l).1
  have hu := (rateRange k l).2
  have b := rateBound k l hk hl
  have hq := fullUpper k l hk hl
  have H : fullCost k l*guessRate k l≤1-guessRate k l := by
    have z := mul_le_mul_of_nonneg_right hq hnr
    linarith [show ((k:ℝ)+l-1)*guessRate k l=guessRate k l*((k:ℝ)+l)-guessRate k l by ring]
  have t : (l:ℝ)/((k:ℝ)+l+1)≤(l:ℝ)/(l+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have J : guessRate k l-guessRate (k+1) l=guessRate k l*((l:ℝ)/((k:ℝ)+l+1)) := by
    rw [rateNext]; field_simp <;> ring
  have c := costNext k l
  have u : fullCost k l*(guessRate k l-guessRate (k+1) l)≤(1-guessRate k l)*(fullCost (k+1) l-fullCost k l) := by
    rw [J,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans
      (mul_le_mul_of_nonneg_left (t.trans c) (by linarith))
  exact (div_le_div_iff₀ q1 q0).mpr (by nlinarith)

private theorem weights (k l : ℕ) : negativeRate (k+1) (l+1)+positiveRate (k+1) (l+1)=1 := by
  unfold negativeRate positiveRate; rw [←add_div,div_self (by positivity)]

private theorem costStep (k l : ℕ) : fullCost (k+1) (l+1)=1+
    negativeRate (k+1) (l+1)*fullCost k (l+1)+positiveRate (k+1) (l+1)*fullCost (k+1) l := by
  unfold fullCost negativeRate positiveRate; push_cast
  field_simp <;> ring

private theorem fullPerformance (k l : ℕ) : performance (full k l)=(fullCost k l,1) := by
  induction n : k+l using Nat.strong_induction_on generalizing k l with
  | h n ih =>
    cases k with
    | zero => simp [full,performance,fullCost,guessRate]
    | succ k =>
      cases l with
      | zero => simp [full,performance,fullCost,guessRate]
      | succ l =>
        rw [full,performance,ih (k+(l+1)) (by omega) k (l+1) rfl,
          ih (k+1+l) (by omega) (k+1) l rfl]
        simp [←costStep,weights]

private theorem utility {k l : ℕ} (p : Policy k l) (toll : ℝ)
    (hs : k=0 ∨ l=0 ∨ toll≤slope k l) : (performance p).2-toll*(performance p).1≤1-toll*fullCost k l := by
  induction p with
  | @guess k l =>
    by_cases hk : k=0
    · subst k; simp [performance,guessRate,fullCost]
    by_cases hl : l=0
    · subst l; simp [performance,guessRate,fullCost]
    have hs' := (hs.resolve_left hk).resolve_left hl
    have h := (le_div_iff₀ (fullPos k l (by omega) (by omega))).mp hs'
    simp only [performance, mul_zero, sub_zero]; linarith
  | @ask k l left right ihl ihr =>
    have hs' : toll≤slope (k+1) (l+1) := by simpa using hs
    have a : k=0 ∨ l+1=0 ∨ toll≤slope k (l+1) := by
      by_cases hk : k=0
      · exact Or.inl hk
      · exact Or.inr (Or.inr (hs'.trans (slopeNext _ _ (by omega) (by omega))))
    have b : k+1=0 ∨ l=0 ∨ toll≤slope (k+1) l := by
      by_cases hl : l=0
      · exact Or.inr (Or.inl hl)
      · have v := slopeNext l (k+1) (by omega) (by omega)
        rw [rSymm (l+1) (k+1),rSymm l (k+1)] at v
        exact Or.inr (Or.inr (hs'.trans v))
    let A := negativeRate (k+1) (l+1)
    let B := positiveRate (k+1) (l+1)
    have f := mul_le_mul_of_nonneg_left (ihl a) (show 0≤A by unfold A negativeRate; positivity)
    have g := mul_le_mul_of_nonneg_left (ihr b) (show 0≤B by unfold B positiveRate; positivity)
    have w : A+B=1 := weights k l
    change A*(performance left).2+B*(performance right).2-
      toll*(1+A*(performance left).1+B*(performance right).1)≤1-toll*fullCost (k+1) (l+1)
    rw [costStep]; change _≤1-toll*(1+A*fullCost k (l+1)+B*fullCost (k+1) l)
    nlinarith

private theorem successBound {k l : ℕ} (p : Policy k l) : (performance p).2≤1 := by
  induction p with
  | guess => exact (rateRange _ _).2
  | @ask k l left right h₁ h₂ =>
    let A := negativeRate (k+1) (l+1)
    let B := positiveRate (k+1) (l+1)
    change A*(performance left).2+B*(performance right).2≤1
    rw [←weights k l]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left h₁ (show 0≤A by unfold A negativeRate; positivity))
      (by simpa using mul_le_mul_of_nonneg_left h₂ (show 0≤B by unfold B positiveRate; positivity))

end TwoClassRecovery

open TwoClassRecovery

theorem solution (k l : ℕ) (hk : 0<k) (hl : 0<l) (budget : ℝ) (hbudget : 0≤budget) :
    (∀ (n : ℕ) (p : Fin n → Policy k l) (w : Fin n → ℝ), (∀ i,0≤w i) →
      (∑ i,w i)=1 → (∑ i,w i*(performance (p i)).1)≤budget →
      (∑ i,w i*(performance (p i)).2)≤envelope k l budget) ∧
    (performance (full k l)=(fullCost k l,1)) ∧
    (∃ t : ℝ, 0≤t ∧ t≤1 ∧ t*fullCost k l≤budget ∧
      (1-t)*guessRate k l+t=envelope k l budget) := by
  have Q := fullPos k l hk hl
  have hr := (rateRange k l).2
  have R : 0≤slope k l := by unfold slope; exact div_nonneg (sub_nonneg.mpr hr) Q.le
  have E : 1-slope k l*fullCost k l=guessRate k l := by
    unfold slope; rw [div_mul_cancel₀ _ Q.ne']; ring
  refine ⟨?_,fullPerformance k l,?_⟩
  · intro n p w hw norm cap
    unfold envelope
    apply le_min
    · calc
        _ ≤ ∑ i,w i := Finset.sum_le_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (successBound (p i)) (hw i))
        _ = _ := norm
    · have S (i : Fin n) : (performance (p i)).2≤guessRate k l+slope k l*(performance (p i)).1 := by
        have z := utility (p i) (slope k l) (Or.inr (Or.inr le_rfl))
        rw [E] at z; linarith
      calc
        _ ≤ ∑ i,w i*(guessRate k l+slope k l*(performance (p i)).1) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (S i) (hw i))
        _ = guessRate k l+slope k l*(∑ i,w i*(performance (p i)).1) := by
          simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,norm,one_mul]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intros; ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left cap R) _
  · by_cases h : fullCost k l≤budget
    · refine ⟨1,by norm_num,le_rfl,by simpa using h,?_⟩
      have x := mul_le_mul_of_nonneg_left h R
      unfold envelope; rw [min_eq_left (by linarith)]; ring
    · have z := le_of_not_ge h
      refine ⟨budget/fullCost k l,div_nonneg hbudget Q.le,(div_le_iff₀ Q).mpr (by simpa using z),?_,?_⟩
      · rw [div_mul_cancel₀ _ Q.ne']
      · have x := mul_le_mul_of_nonneg_left z R
        unfold envelope; rw [min_eq_right (by linarith),slope]
        ring
