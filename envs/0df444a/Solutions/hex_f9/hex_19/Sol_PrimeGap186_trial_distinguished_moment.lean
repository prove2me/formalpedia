-- Prove2me | solution 1 for PrimeGap186.trial_distinguished_moment
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:59:53.886287+00:00
-- url     : https://prove2.me/submissions/21c6b525-0784-44d2-9f07-baa5ea2251bc

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
noncomputable section
namespace PrimeGap186.MarkedRow

variable {N d : ℕ}
abbrev Sig := Multiset ℕ
abbrev Row := ℕ → Sig → ℝ
def rad (x : Fin d → Fin N) := ∑ i, (x i).val
def moment (a t : Fin N → ℝ) (d r : ℕ) (s : Sig) :=
  ∑ x : Fin d → Fin N with rad x = r,
    (∏ i, a (x i)) * angularMonomial s (t ∘ x)
def init : Row := fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0
def advance (a t : Fin N → ℝ) (m : Row) : Row := fun r s =>
  ∑ j : Fin N with j.val ≤ r, a j *
    (s.antidiagonal.map (fun p =>
      (p.1.map (fun e => t j ^ e)).prod * m (r - j.val) p.2)).sum

lemma start (a t : Fin N → ℝ) : moment a t 0 = init := by
  funext r s
  by_cases h : r = 0 <;> simp [moment, rad, angularMonomial, init, h, eq_comm]

lemma nextRow (a t : Fin N → ℝ) (d : ℕ) :
    moment a t (d+1) = advance a t (moment a t d) := by
  funext r s
  unfold moment advance
  rw [Finset.sum_filter, ← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => Fin N)),
      Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, rad, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.prod_univ_succ, angularMonomial, Function.comp_apply]
  by_cases hj : j.val ≤ r
  · rw [if_pos hj]
    simp only [Finset.mul_sum, Multiset.sum_map_sum]
    erw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have he : j.val + (∑ i, (x i).val) = r ↔ (∑ i, (x i).val) = r - j.val := by omega
    by_cases h : (∑ i, (x i).val) = r - j.val
    · erw [if_pos (he.mpr h), if_pos h, Multiset.prod_map_add]
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
      congr 1
      apply Multiset.map_congr rfl
      intro p _
      ring
    · erw [if_neg (mt he.mp h), if_neg h]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (by omega)

def table (a t : Fin N → ℝ) (d : ℕ) : Row :=
  Nat.rec (motive := fun _ => Row) init (fun _ => advance a t) d
theorem table_eq (a t : Fin N → ℝ) (d : ℕ) : table a t d = moment a t d := by
  induction d with
  | zero => exact (start a t).symm
  | succ d ih =>
    rw [nextRow, ← ih]
    rfl
def weighted (a t : Fin N → ℝ) (r : ℕ) (s : Sig) (e : ℕ) (i : Fin (d+1)) :=
  ∑ x : Fin (d+1) → Fin N with rad x = r,
    (∏ j, a (x j)) * angularMonomial s (t ∘ x) * t (x i)^e

lemma symm (a t : Fin N → ℝ) (r : ℕ) (s : Sig) (e : ℕ) (i : Fin (d+1)) :
    weighted a t r s e i = weighted a t r s e (0 : Fin (d+1)) := by
  let τ := Equiv.swap (0 : Fin (d+1)) i
  let E := Equiv.arrowCongr τ (Equiv.refl (Fin N))
  unfold weighted
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Fintype.sum_equiv E
  intro x
  have he (j) : E x j = x (τ.symm j) := rfl
  have hr : rad (E x) = rad x := Equiv.sum_comp τ.symm (fun j => (x j).val)
  have hw : (∏ j, a (E x j)) = ∏ j, a (x j) := Equiv.prod_comp τ.symm (fun j => a (x j))
  have hs : angularMonomial s (t ∘ E x) = angularMonomial s (t ∘ x) := by
    unfold angularMonomial
    congr 1
    apply Multiset.map_congr rfl
    intro m _
    exact Equiv.sum_comp τ.symm (fun j => t (x j)^m)
  rw [hr,hw,hs,he]
  simp [τ]

lemma first (a t : Fin N → ℝ) (r : ℕ) (s : Sig) (e : ℕ) :
    weighted a t r s e (0 : Fin (d+1)) =
      ∑ j : Fin N with j.val ≤ r, a j * t j ^ e *
        (s.antidiagonal.map (fun p =>
          (p.1.map (fun m => t j ^ m)).prod * moment a t d (r - j.val) p.2)).sum := by
  unfold weighted moment
  rw [Finset.sum_filter, ← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => Fin N)),
      Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, rad, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.prod_univ_succ, angularMonomial, Function.comp_apply]
  by_cases hj : j.val ≤ r
  · rw [if_pos hj]
    simp only [Finset.mul_sum, Multiset.sum_map_sum]
    erw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have he : j.val + (∑ i, (x i).val) = r ↔ (∑ i, (x i).val) = r - j.val := by omega
    by_cases h : (∑ i, (x i).val) = r - j.val
    · erw [if_pos (he.mpr h), if_pos h, Multiset.prod_map_add]
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
      rw [mul_comm _ (t j ^ e), ← Multiset.sum_map_mul_left]
      congr 1
      apply Multiset.map_congr rfl
      intro p _
      ring
    · erw [if_neg (mt he.mp h), if_neg h]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (by omega)


end PrimeGap186.MarkedRow
open PrimeGap186.MarkedRow
set_option maxHeartbeats 1500000 in
theorem solution (N d r e : ℕ) (a t : Fin N → ℝ) (s : Multiset ℕ) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    M (d+1) r (e ::ₘ s) = ((d+1 : ℕ) : ℝ) *
      ∑ j : Fin N with j.val ≤ r, a j * t j ^ e *
        (s.antidiagonal.map (fun p =>
          (p.1.map (fun v => t j ^ v)).prod * M d (r - j.val) p.2)).sum := by
  intro M
  have hM (n : ℕ) : M n = moment a t n := table_eq a t n
  simp_rw [hM]
  rw [← first]
  calc
    _ = ∑ i : Fin (d+1), weighted a t r s e i := by
      unfold moment weighted
      rw [Finset.sum_comm (s := Finset.univ)]
      apply Finset.sum_congr rfl
      intro x _
      simp only [angularMonomial,Multiset.map_cons,Multiset.prod_cons,Function.comp_apply,
        ← Finset.mul_sum]
      ring
    _ = _ := by
      have h : (fun i : Fin (d+1) => weighted a t r s e i) = fun _ => weighted a t r s e (0 : Fin (d+1)) := funext (symm a t r s e)
      rw [show (∑ i : Fin (d+1), weighted a t r s e i) = ∑ _i : Fin (d+1), weighted a t r s e (0 : Fin (d+1)) from Finset.sum_congr rfl (fun i _ => congrFun h i)]
      simp
