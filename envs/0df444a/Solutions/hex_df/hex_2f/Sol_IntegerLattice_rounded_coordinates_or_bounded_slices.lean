-- Prove2me | solution 1 for IntegerLattice.rounded_coordinates_or_bounded_slices
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T17:37:08.453846+00:00
-- url     : https://prove2.me/submissions/e426fac7-287e-4818-987e-9b254b7750a6

import Mathlib
noncomputable section
open Finset
namespace PackingLatticeBranch
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def latticePoint {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (z : Fin n→ℤ) := ∑ i,(z i:ℝ) • b i
def rounded {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (p : E n) :=fun i=>round (b.repr p i)
theorem roundError {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (p : E n) :
    ‖p-latticePoint b (rounded b p)‖ ≤ ∑ i,(1/2:ℝ)*‖b i‖ :=by
  have eq : p-latticePoint b (rounded b p)=∑ i,(b.repr p i-(rounded b p i:ℝ)) • b i :=by
    simp only [sub_smul,Finset.sum_sub_distrib,b.sum_repr,latticePoint]
  rw [eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _)
theorem coordinateOfPoint {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (z : Fin n→ℤ) (i : Fin n) :
    b.repr (latticePoint b z) i=(z i:ℝ) :=by
  simp [latticePoint,Finsupp.finsetSum_apply,b.repr_self,Finsupp.single_apply,Finset.sum_ite_eq',apply_ite,smul_ite]
theorem shortOrSlice {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (p : E n) (u : Fin n→E n)
    (dual : ∀ i x,b.repr x i=inner ℝ (u i) x) (C H : ℕ) (hH : 0<H)
    (shape : ∀ i,‖b i‖*‖u i‖ ≤ (C:ℝ)) (eps : ℝ) (limit : (n:ℝ)*C ≤ 2*eps*(H:ℝ)) :
    ‖p-latticePoint b (rounded b p)‖ ≤ eps ∨
    ∃ i : Fin n,‖u i‖ ≤ (H:ℝ) ∧ ∀ z : Fin n→ℤ,‖latticePoint b z-p‖ ≤ 1 →
      z i ∈ Finset.Icc (⌊b.repr p i⌋-(H:ℤ)) (⌊b.repr p i⌋+(H:ℤ)) :=by
  classical
  by_cases sm : ∃ i,‖u i‖ ≤ (H:ℝ)
  · obtain ⟨i,hi⟩:=sm;right;refine ⟨i,hi,?_⟩;intro z hz
    have ip : |(z i:ℝ)-b.repr p i| ≤ (H:ℝ) :=by
      rw [←coordinateOfPoint b z i,dual i (latticePoint b z),dual i p,←inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hi hz (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _))
    obtain ⟨l,h⟩:=abs_le.mp ip
    have lo:=Int.floor_le (b.repr p i);have up:=Int.lt_floor_add_one (b.repr p i)
    refine Finset.mem_Icc.mpr ⟨?_,?_⟩
    · exact_mod_cast (show ((⌊b.repr p i⌋:ℤ):ℝ)-(H:ℝ) ≤ (z i:ℝ) by linarith)
    · apply Int.lt_add_one_iff.mp
      exact_mod_cast (show (z i:ℝ)<((⌊b.repr p i⌋:ℤ):ℝ)+(H:ℝ)+1 by linarith)
  · left;push_neg at sm
    have sz (i : Fin n) : ‖b i‖ ≤ (C:ℝ)/(H:ℝ) :=by
      apply (le_div_iff₀ (by exact_mod_cast hH)).mpr
      exact (mul_le_mul_of_nonneg_left (sm i).le (norm_nonneg _)).trans (shape i)
    have h:=(roundError b p).trans (Finset.sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (sz i) (by norm_num : (0:ℝ) ≤ 1/2)))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    refine h.trans ?_;have pos : (0:ℝ)<H :=by exact_mod_cast hH
    field_simp;linarith
end PackingLatticeBranch
end

theorem solution {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n))
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (dual : ∀ i x, b.repr x i = inner ℝ (u i) x)
    (C H : ℕ) (hH : 0 < H) (shape : ∀ i, ‖b i‖ * ‖u i‖ ≤ (C : ℝ))
    (ε : ℝ) (limit : (n : ℝ) * C ≤ 2 * ε * (H : ℝ)) :
    ‖p - ∑ i, ((round (b.repr p i) : ℤ) : ℝ) • b i‖ ≤ ε ∨
    ∃ i : Fin n, ‖u i‖ ≤ (H : ℝ) ∧ ∀ z : Fin n → ℤ, ‖(∑ j, (z j : ℝ) • b j) - p‖ ≤ 1 →
      z i ∈ Finset.Icc (⌊b.repr p i⌋ - (H : ℤ)) (⌊b.repr p i⌋ + (H : ℤ)) := PackingLatticeBranch.shortOrSlice b p u dual C H hH shape ε limit
