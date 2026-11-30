-- Prove2me | solution 1 for LeeYangGap.SpectralGap.asano_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:13:12.723068+00:00
-- url     : https://prove2.me/submissions/37855818-90d2-48e5-8a1e-16d17ebf8f8d

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace ASANOAux

/-- two-variable Asano lemma -/
theorem asano2 (A B C D : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0)
    (y : ℂ) (hy : ‖y‖ < 1) : A + D * y ≠ 0 := by
  intro hAy
  have hA : A ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  by_cases hD : D = 0
  · apply hA; simpa [hD] using hAy
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim D (B + C) A)
  set r1 := (-(B + C) + s) / (2 * D)
  set r2 := (-(B + C) - s) / (2 * D)
  have hq := quadratic_eq_zero_iff hD hs
  have h1 : D * (r1 * r1) + (B + C) * r1 + A = 0 := (hq r1).2 (Or.inl rfl)
  have h2 : D * (r2 * r2) + (B + C) * r2 + A = 0 := (hq r2).2 (Or.inr rfl)
  have hprod : r1 * r2 = -y := by
    have hy' : y = -A / D := by field_simp; linear_combination hAy
    rw [hy']
    simp only [r1, r2, discrim] at hs ⊢
    field_simp
    linear_combination hs
  have hn : ‖r1‖ * ‖r2‖ < 1 := by rw [← norm_mul, hprod, norm_neg]; exact hy
  by_cases hr1 : ‖r1‖ < 1
  · exact h r1 r1 hr1 hr1 (by linear_combination h1)
  · have hr2 : ‖r2‖ < 1 := by
      by_contra hc; push Not at hr1 hc; nlinarith [norm_nonneg r1, norm_nonneg r2]
    exact h r2 r2 hr2 hr2 (by linear_combination h2)

variable {n : ℕ}

def Phi (c : Config n → Config n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ a : Config n, ∑ b : Config n, c a b * ∏ i, M i (a i) (b i)

def rank1 (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun p q => u ^ p.val * v ^ q.val
def dg (y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun p q => if p = q then y ^ p.val else 0
def E (p q : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := fun r s => if r = p ∧ s = q then 1 else 0

theorem prod_update (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (a b : Config n) :
    ∏ i, (Function.update M j N) i (a i) (b i) =
      N (a j) (b j) * ∏ i ∈ Finset.univ.erase j, M i (a i) (b i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem phi_update (c : Config n → Config n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin n) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    Phi c (Function.update M j N) =
      ∑ p : Fin 2, ∑ q : Fin 2, N p q * Phi c (Function.update M j (E p q)) := by
  simp only [Phi, prod_update]
  have pw : ∀ a b : Config n, c a b * (N (a j) (b j) * ∏ i ∈ Finset.univ.erase j, M i (a i) (b i)) =
      ∑ p : Fin 2, ∑ q : Fin 2, N p q *
        (c a b * (E p q (a j) (b j) * ∏ i ∈ Finset.univ.erase j, M i (a i) (b i))) := by
    intro a b
    generalize a j = r
    generalize b j = s
    fin_cases r <;> fin_cases s <;> simp [E, Fin.sum_univ_two] <;> ring
  simp_rw [pw, Finset.mul_sum]
  calc _ = ∑ a : Config n, ∑ p : Fin 2, ∑ b : Config n, ∑ q : Fin 2, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : Fin 2, ∑ a : Config n, ∑ b : Config n, ∑ q : Fin 2, _ := Finset.sum_comm
    _ = ∑ p : Fin 2, ∑ a : Config n, ∑ q : Fin 2, ∑ b : Config n, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def Mfam (T : Finset (Fin n)) (u v y : Fin n → ℂ) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => if i ∈ T then dg (y i) else rank1 (u i) (v i)

theorem upd_rank1 (T : Finset (Fin n)) (u v y : Fin n → ℂ) (j : Fin n) (hj : j ∉ T) (u' v' : ℂ) :
    Function.update (Mfam T u v y) j (rank1 u' v') =
      Mfam T (Function.update u j u') (Function.update v j v') y := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [Mfam, hj]
  · simp [Mfam, Function.update_of_ne hij]

theorem upd_dg (T : Finset (Fin n)) (u v y : Fin n → ℂ) (j : Fin n) :
    Function.update (Mfam T u v y) j (dg (y j)) = Mfam (insert j T) u v y := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [Mfam]
  · simp [Mfam, Function.update_of_ne hij, Finset.mem_insert, hij]

theorem main_ind (c : Config n → Config n → ℂ)
    (hc : ∀ u v : Fin n → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖v i‖ < 1) →
      ∑ a : Config n, ∑ b : Config n, c a b * (∏ i, u i ^ (a i).val) * ∏ i, v i ^ (b i).val ≠ 0)
    (T : Finset (Fin n)) :
    ∀ u v y : Fin n → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖v i‖ < 1) → (∀ i, ‖y i‖ < 1) →
      Phi c (Mfam T u v y) ≠ 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro u v y hu hv _
    have := hc u v hu hv
    convert this using 1
    simp only [Phi, Mfam, Finset.notMem_empty, if_false, rank1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  | insert j T hj ih =>
    intro u v y hu hv hy
    rw [← upd_dg T u v y j]
    set M0 := Mfam T u v y
    set A := Phi c (Function.update M0 j (E 0 0))
    set Bc := Phi c (Function.update M0 j (E 1 0))
    set Cc := Phi c (Function.update M0 j (E 0 1))
    set D := Phi c (Function.update M0 j (E 1 1))
    have hr : ∀ u' v' : ℂ, Phi c (Function.update M0 j (rank1 u' v')) =
        A + Bc * u' + Cc * v' + D * u' * v' := by
      intro u' v'
      rw [phi_update]
      simp only [Fin.sum_univ_two, rank1]
      simp; ring
    have hd : Phi c (Function.update M0 j (dg (y j))) = A + D * y j := by
      rw [phi_update]
      simp only [Fin.sum_univ_two, dg]
      simp only [A, D]
      simp
      ring
    rw [hd]
    apply asano2 A Bc Cc D _ (y j) (hy j)
    intro u' v' hu' hv'
    rw [← hr, upd_rank1 T u v y j hj]
    apply ih
    · intro i; by_cases hij : i = j
      · subst hij; simpa using hu'
      · simpa [Function.update_of_ne hij] using hu i
    · intro i; by_cases hij : i = j
      · subst hij; simpa using hv'
      · simpa [Function.update_of_ne hij] using hv i
    · exact hy

end ASANOAux

open ASANOAux in
theorem solution {n : ℕ} (c : Config n → Config n → ℂ)
    (hc : ∀ u v : Fin n → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖v i‖ < 1) →
      ∑ a : Config n, ∑ b : Config n, c a b * (∏ i, u i ^ (a i).val) * ∏ i, v i ^ (b i).val ≠ 0)
    (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) :
    ∑ a : Config n, c a a * ∏ i, y i ^ (a i).val ≠ 0 := by
  have h := main_ind c hc Finset.univ 0 0 y (by simp) (by simp) hy
  convert h using 1
  simp only [Phi, Mfam, Finset.mem_univ, if_true, dg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra hc'; push Not at hc'; exact hba (funext fun i => (hc' i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp
