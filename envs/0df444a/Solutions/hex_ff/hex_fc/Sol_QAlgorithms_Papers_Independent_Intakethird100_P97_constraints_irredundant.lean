-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P97.constraints_irredundant
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:57:39.665372+00:00
-- url     : https://prove2.me/submissions/dc098602-d41c-4145-adf8-1b7e71b29f5e

import Definitions.hex_8c.hex_95.Def_QAlgorithms_Papers_Independent_Intakethird100_P97

noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P97

namespace IrrHelp

theorem ent_of_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : IsSelfAdjoint M)
    (c : ℝ) (hsq : M * M = (c : ℂ) • M) (htr : M.trace = 1) :
    vnEntropy M = -Real.logb 2 c := by
  have h1 : cfc (fun x : ℝ => x ^ 2) M = cfc (fun x : ℝ => c * x) M := by
    rw [cfc_pow_id M 2, cfc_const_mul_id c M, pow_two, hsq]
    rw [Complex.coe_smul]
  have hspec := eqOn_of_cfc_eq_cfc h1
  have key : cfc (fun x : ℝ => x * Real.logb 2 x) M = cfc (fun x : ℝ => (Real.logb 2 c) * x) M := by
    apply cfc_congr
    intro x hx
    have := hspec hx
    simp only at this
    have : x = 0 ∨ x = c := by
      have : x * (x - c) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; exact h
      · right; linarith
    rcases this with rfl | rfl
    · simp
    · ring
  rw [vnEntropy, key, cfc_const_mul_id _ M, Matrix.trace_smul, htr]
  simp


variable {dims : Fin 4 → ℕ}

def jn (s : Finset (Fin 4)) (x : ((i : {i : Fin 4 // i ∈ s}) → Fin (dims i.1)) ×
      ((i : {i : Fin 4 // i ∉ s}) → Fin (dims i.1))) : FullRegister dims :=
  fun i => if h : i ∈ s then x.1 ⟨i, h⟩ else x.2 ⟨i, h⟩

def rs (s : Finset (Fin 4)) (x : FullRegister dims) : (i : {i : Fin 4 // i ∈ s}) → Fin (dims i.1) :=
  fun i => x i.1
def rc (s : Finset (Fin 4)) (x : FullRegister dims) : (i : {i : Fin 4 // i ∉ s}) → Fin (dims i.1) :=
  fun i => x i.1

theorem jn_eq_iff (s : Finset (Fin 4)) (a : (i : {i : Fin 4 // i ∈ s}) → Fin (dims i.1))
    (c : (i : {i : Fin 4 // i ∉ s}) → Fin (dims i.1)) (x : FullRegister dims) :
    jn s (a, c) = x ↔ a = rs s x ∧ c = rc s x := by
  constructor
  · rintro rfl
    constructor
    · funext i; simp [jn, rs, rc, i.2]
    · funext i; simp [jn, rs, rc, i.2]
  · rintro ⟨rfl, rfl⟩
    funext i
    by_cases h : i ∈ s <;> simp [jn, rs, rc, h]

theorem jn_inj (s : Finset (Fin 4)) (a b : (i : {i : Fin 4 // i ∈ s}) → Fin (dims i.1))
    (c : (i : {i : Fin 4 // i ∉ s}) → Fin (dims i.1)) (h : jn s (a, c) = jn s (b, c)) : a = b := by
  have := (jn_eq_iff s a c _).mp h
  rw [this.1]; funext i; simp [jn, rs, rc, i.2]

def pw (x0 x1 : FullRegister dims) (x : FullRegister dims) : ℂ :=
  (if x = x0 then 1/2 else 0) + (if x = x1 then 1/2 else 0)

theorem red (x0 x1 : FullRegister dims) (s : Finset (Fin 4)) :
    fourPartyReduction (Matrix.diagonal (pw x0 x1)) s =
      Matrix.diagonal (fun a => (if a = rs s x0 then 1/2 else 0) +
        (if a = rs s x1 then 1/2 else 0)) := by
  classical
  ext a b
  change (∑ c, Matrix.diagonal (pw x0 x1) (jn s (a, c)) (jn s (b, c))) = _
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, pw, Finset.sum_add_distrib, jn_eq_iff]
    simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · rw [Matrix.diagonal_apply_ne _ hab]
    apply Finset.sum_eq_zero
    intro c _
    rw [Matrix.diagonal_apply_ne]
    intro h; exact hab (jn_inj s a b c h)


open scoped ComplexOrder

theorem half_nn : (0:ℂ) ≤ 1/2 := by
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring]
  exact_mod_cast (by norm_num : (0:ℝ) ≤ 1/2)

def mm {κ : Type*} [DecidableEq κ] (r0 r1 : κ) (a : κ) : ℂ :=
  (if a = r0 then 1/2 else 0) + (if a = r1 then 1/2 else 0)

theorem mm_nonneg {κ : Type*} [DecidableEq κ] (r0 r1 : κ) : 0 ≤ mm r0 r1 := by
  intro a; simp only [mm, Pi.zero_apply]; split_ifs <;> norm_num <;> exact half_nn

theorem ent_mm {κ : Type*} [Fintype κ] [DecidableEq κ] (r0 r1 : κ) :
    vnEntropy (Matrix.diagonal (mm r0 r1)) = if r0 = r1 then 0 else 1 := by
  have hsa : IsSelfAdjoint (Matrix.diagonal (mm r0 r1)) := (Matrix.PosSemidef.diagonal (mm_nonneg r0 r1)).1
  have htr : (Matrix.diagonal (mm r0 r1)).trace = 1 := by
    rw [Matrix.trace_diagonal]; simp [mm, Finset.sum_add_distrib]; norm_num
  split_ifs with h
  · subst h
    rw [ent_of_sq _ hsa 1 ?_ htr]
    · simp
    · rw [Matrix.diagonal_mul_diagonal]; ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, mm]
      split_ifs <;> norm_num
  · rw [ent_of_sq _ hsa (1/2) ?_ htr]
    · simp [Real.logb_inv]
    · rw [Matrix.diagonal_mul_diagonal]; ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, mm]
      split_ifs <;> simp_all

theorem pw_dens (x0 x1 : FullRegister dims) : IsDensityMatrix (Matrix.diagonal (pw x0 x1)) := by
  refine ⟨Matrix.PosSemidef.diagonal ?_, ?_⟩
  · intro a; simp only [pw, Pi.zero_apply]; split_ifs <;> norm_num <;> exact half_nn
  · rw [Matrix.trace_diagonal]; simp [pw, Finset.sum_add_distrib]; norm_num

def st (hd : ∀ i, 0 < dims i) (x0 x1 : FullRegister dims) : FourPartyState :=
  ⟨dims, hd, Matrix.diagonal (pw x0 x1), pw_dens x0 x1⟩

theorem ent_st (hd : ∀ i, 0 < dims i) (x0 x1 : FullRegister dims) (s : Finset (Fin 4)) :
    fourPartyEntropyBits (st hd x0 x1) s = if rs s x0 = rs s x1 then 0 else 1 := by
  unfold fourPartyEntropyBits st
  dsimp only
  rw [red]
  exact ent_mm _ _


def X1 (T : Finset (Fin 4)) : FullRegister (fun _ => 2) := fun i => if i ∈ T then 1 else 0

theorem hd2 : ∀ i : Fin 4, 0 < (fun _ => 2 : Fin 4 → ℕ) i := fun _ => by norm_num

theorem ent_T (T s : Finset (Fin 4)) :
    fourPartyEntropyBits (st hd2 (fun _ => 0) (X1 T)) s = if Disjoint s T then 0 else 1 := by
  rw [ent_st]
  congr 1
  apply propext
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi hiT
    have := congrFun h ⟨i, hi⟩
    simp [rs, X1, hiT] at this
  · intro h; funext i
    simp [rs, X1, h i.2]

end IrrHelp

open QAlgorithms.Papers.Independent.Intakethird100.P97 in
attribute [local instance] Classical.propDecidable Classical.decEq in
theorem solution :
    ∀ t : Finset (Fin 3), t ≠ Finset.univ →
      ∃ q : FourPartyState, (∀ i ∈ t, constraintValue (fourPartyEntropyBits q) i = 0) ∧
        mutualValue (fourPartyEntropyBits q) ({2} : Finset (Fin 4)) ({3} : Finset (Fin 4)) <
          mutualValue (fourPartyEntropyBits q) ({2} : Finset (Fin 4)) (({0} : Finset (Fin 4)) ∪ ({1} : Finset (Fin 4))) := by
  intro t ht
  obtain ⟨j, hj⟩ : ∃ j, j ∉ t := by
    by_contra h; push_neg at h; exact ht (Finset.eq_univ_iff_forall.mpr h)
  fin_cases j
  · refine ⟨IrrHelp.st IrrHelp.hd2 (fun _ => 0) (IrrHelp.X1 {0, 2}), ?_, ?_⟩
    · intro i hi
      fin_cases i
      · exact absurd hi hj
      all_goals simp [constraintValue, conditionalMutualValue, IrrHelp.ent_T]
    · simp [mutualValue, IrrHelp.ent_T]
  · refine ⟨IrrHelp.st IrrHelp.hd2 (fun _ => 0) (IrrHelp.X1 {1, 2}), ?_, ?_⟩
    · intro i hi
      fin_cases i
      · simp [constraintValue, conditionalMutualValue, IrrHelp.ent_T]
      · exact absurd hi hj
      · simp [constraintValue, conditionalMutualValue, IrrHelp.ent_T]
    · simp [mutualValue, IrrHelp.ent_T]
  · refine ⟨IrrHelp.st IrrHelp.hd2 (fun _ => 0) (IrrHelp.X1 {0, 1, 2}), ?_, ?_⟩
    · intro i hi
      fin_cases i
      · simp [constraintValue, conditionalMutualValue, IrrHelp.ent_T]
      · simp [constraintValue, conditionalMutualValue, IrrHelp.ent_T]
      · exact absurd hi hj
    · simp [mutualValue, IrrHelp.ent_T]
