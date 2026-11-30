-- Prove2me | solution 1 for SublinearPauli.Fidelity.lab_norm_counting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:12.096185+00:00
-- url     : https://prove2.me/submissions/1f57f229-c4b6-4fd6-a6c0-fe028707e266

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear SublinearPauli.Fidelity

lemma lsAux_letter_sum (f : Letter → ℝ) :
    ∑ L, f L = f Letter.I + f Letter.X + f Letter.Y + f Letter.Z := by
  show ∑ L ∈ ({Letter.I, Letter.X, Letter.Y, Letter.Z} : Finset Letter), f L = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

lemma lsAux_pair_prod {N : ℕ} (h : Fin N → Letter → Letter → ℝ) :
    ∑ Q : PauliString N, ∑ Q' : PauliString N, ∏ j, h j (Q j) (Q' j) =
      ∏ j, ∑ L, ∑ L', h j L L' := by
  have h1 : ∀ j, ∑ L, ∑ L', h j L L' = ∑ p : Letter × Letter, h j p.1 p.2 := fun j =>
    (Fintype.sum_prod_type' (fun L L' => h j L L')).symm
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  rw [← Fintype.sum_prod_type' (fun (Q Q' : PauliString N) => ∏ j, h j (Q j) (Q' j))]
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Letter) (fun _ => Letter)).symm _ _
    (fun x => rfl))

/-- per-letter compatibility weight -/
noncomputable def lsE (L L' : Letter) : ℝ :=
  if L = L' ∨ L = Letter.I ∨ L' = Letter.I then
    (if L = L' ∧ L ≠ Letter.I then 1 else 1 / 3) else 0

def lsSd (L L' : Letter) : Letter :=
  if L = L' then Letter.I else if L = Letter.I then L' else L

lemma lsAux_factor {N : ℕ} (Q Q' : PauliString N) :
    (if Compatible Q Q' then (1 : ℝ) / (3 : ℝ) ^ (N - weight (inter Q Q')) else 0) =
      ∏ j, lsE (Q j) (Q' j) := by
  classical
  by_cases hc : Compatible Q Q'
  · rw [if_pos hc]
    have : ∀ j, lsE (Q j) (Q' j) = if Q j = Q' j ∧ Q j ≠ Letter.I then 1 else 1 / 3 := by
      intro j; unfold lsE; rw [if_pos (hc j)]
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
    have hw : weight (inter Q Q') =
        (Finset.univ.filter fun j => Q j = Q' j ∧ Q j ≠ Letter.I).card := by
      unfold weight inter
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : Q j = Q' j <;> simp [h]
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N))) (fun j => Q j = Q' j ∧ Q j ≠ Letter.I)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    rw [hw, one_div_pow]
    congr 2
    omega
  · rw [if_neg hc]
    unfold Compatible at hc
    push Not at hc
    obtain ⟨j, hj⟩ := hc
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold lsE
    rw [if_neg]
    tauto

lemma lsAux_count {N : ℕ} (g : PauliString N → ℝ) :
    (∑ Q : PauliString N, ∑ Q' : PauliString N,
      if Compatible Q Q' then g (symmDiff Q Q') / (3 : ℝ) ^ (N - weight (inter Q Q')) else 0) =
      ∑ Z : PauliString N, g Z * ∏ j, (if Z j = Letter.I then (10 / 3 : ℝ) else 2 / 3) := by
  classical
  have step1 : ∀ Q Q' : PauliString N,
      (if Compatible Q Q' then g (symmDiff Q Q') / (3 : ℝ) ^ (N - weight (inter Q Q')) else 0) =
        ∑ Z : PauliString N, g Z * ∏ j, ((if lsSd (Q j) (Q' j) = Z j then (1 : ℝ) else 0) *
          lsE (Q j) (Q' j)) := by
    intro Q Q'
    have e1 : (if Compatible Q Q' then g (symmDiff Q Q') / (3 : ℝ) ^ (N - weight (inter Q Q'))
        else 0) = g (symmDiff Q Q') *
          (if Compatible Q Q' then (1 : ℝ) / (3 : ℝ) ^ (N - weight (inter Q Q')) else 0) := by
      split_ifs <;> ring
    rw [e1, lsAux_factor]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_boole]
    have hsd : ∀ Z : PauliString N, (∀ j ∈ Finset.univ, lsSd (Q j) (Q' j) = Z j) ↔
        symmDiff Q Q' = Z := by
      intro Z
      rw [funext_iff]
      simp only [Finset.mem_univ, true_implies]
      rfl
    simp_rw [hsd]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    try simp
  simp_rw [step1]
  conv_lhs => arg 2; ext Q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [lsAux_pair_prod (fun j L L' => (if lsSd L L' = Z j then (1 : ℝ) else 0) * lsE L L')]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [lsAux_letter_sum]
  cases h : Z j <;> simp [lsSd, lsE] <;> norm_num

lemma lsAux_prodc {N : ℕ} (Z : PauliString N) :
    ∏ j, (if Z j = Letter.I then (10 / 3 : ℝ) else 2 / 3) = (10 / 3 : ℝ) ^ N / (5 : ℝ) ^ weight Z := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun j => Z j = Letter.I)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hw : weight Z = (Finset.univ.filter fun j => ¬ Z j = Letter.I).card := rfl
  rw [hw]
  set a := (Finset.univ.filter fun j => Z j = Letter.I).card
  set b := (Finset.univ.filter fun j => ¬ Z j = Letter.I).card
  rw [← hcard, pow_add]
  have h5 : (0 : ℝ) < 5 ^ b := by positivity
  field_simp
  rw [← mul_pow]; norm_num

theorem solution {N : ℕ} (σ : Op N) (γ : ℝ) :
    energyW γ σ = (10 / 3 : ℝ) ^ N *
      ∑ Z : PauliString N, |coeff σ Z| ^ (2 / (1 - γ)) / (5 : ℝ) ^ (weight Z) := by
  unfold energyW
  rw [lsAux_count (fun Z => |coeff σ Z| ^ (2 / (1 - γ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [lsAux_prodc]
  ring
