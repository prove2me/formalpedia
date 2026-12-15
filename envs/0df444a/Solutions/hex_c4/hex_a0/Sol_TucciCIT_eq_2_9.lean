-- Prove2me | solution 1 for TucciCIT.eq_2_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:03:09.241591+00:00
-- url     : https://prove2.me/submissions/45ca045e-206e-4313-b3ac-f0fb6daff5c8

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_13.hex_52.Def_QAlgorithms_Papers_Independent_Gap48_P20
import Definitions.hex_70.hex_5f.Def_TucciCIT_metaDensity
import Definitions.hex_7b.hex_15.Def_TucciCIT_sTanglement
import Definitions.hex_e9.hex_33.Def_TucciCIT_jointProb
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_f9.hex_1b.Def_TucciCIT_entanglementOfFormation

open QAlgorithms QAlgorithms.Papers.Independent.Gap48.P20

namespace P2MAux
open Matrix Polynomial

lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    have : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) = (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma vn_mul_log {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold vnEntropy
  rw [trace_cfc_eq A hH]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.logb]
  field_simp

lemma vn_decomp {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [vn_mul_log A hH, sum_eig_eq A U hU d hA hH]

lemma vn_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    vnEntropy (diagonal fun i => ((d i : ℝ) : ℂ)) * Real.log 2 =
      ∑ i, Real.negMulLog (d i) :=
  vn_decomp _ 1 (Submonoid.one_mem _) d (by simp)

/-- sum over eigenvalues via roots of charpoly -/
lemma sum_eig_roots {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = (A.charpoly.roots.map (fun z => g z.re)).sum := by
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [h2]
  simp [Multiset.map_map]

lemma vn_eq_of_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly * (Polynomial.X : Polynomial ℂ) ^ Fintype.card κ =
      B.charpoly * (Polynomial.X : Polynomial ℂ) ^ Fintype.card ι) :
    vnEntropy A = vnEntropy B := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  rw [vn_mul_log A hA, vn_mul_log B hB, sum_eig_roots A hA, sum_eig_roots B hB]
  have hroots := congrArg Polynomial.roots h
  have hAm : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hBm : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hAm (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_mul (mul_ne_zero hBm (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => Real.negMulLog z.re)).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, Real.negMulLog_zero,
    smul_zero, add_zero] at h3
  exact h3


end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20
open scoped ComplexOrder

lemma marg_eq {X K F : Type*} [Fintype X] [Fintype K] [Fintype F]
    (rho : Matrix X X ℂ) (keep : X → K) (forget : X → F) (comb : K → F → X)
    (h1 : ∀ x, comb (keep x) (forget x) = x)
    (h2 : ∀ k f, keep (comb k f) = k ∧ forget (comb k f) = f) (a b : K) :
    redistributionMarginal rho keep forget a b = ∑ f, rho (comb a f) (comb b f) := by
  classical
  unfold redistributionMarginal
  have step : ∀ x : X, (∑ y, if keep x = a ∧ keep y = b ∧ forget x = forget y then rho x y else 0)
      = if keep x = a then rho x (comb b (forget x)) else 0 := by
    intro x
    by_cases hx : keep x = a
    · simp only [hx, true_and, if_true]
      rw [Finset.sum_eq_single (comb b (forget x))]
      · have := h2 b (forget x)
        simp [this.1, this.2]
      · intro y _ hy
        have : ¬ (keep y = b ∧ forget x = forget y) := by
          rintro ⟨hy1, hy2⟩
          apply hy
          rw [← h1 y, hy1, ← hy2]
        simp [this]
      · simp
    · simp [hx]
  refine (Finset.sum_congr rfl (fun x _ => step x)).trans ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun x _ => forget x) (fun f _ => comb a f) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro f _; simp [(h2 a f).1]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← hx]; exact h1 x
  · intro f _; exact (h2 a f).2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← hx, h1 x]

/-- marginal of a rank-one projector: `W Wᴴ`. -/
lemma marg_W {X K F : Type*} [Fintype X] [Fintype K] [Fintype F]
    (m : X → ℂ) (keep : X → K) (forget : X → F) (comb : K → F → X)
    (h1 : ∀ x, comb (keep x) (forget x) = x)
    (h2 : ∀ k f, keep (comb k f) = k ∧ forget (comb k f) = f) :
    redistributionMarginal (Matrix.of fun i j => m i * star (m j)) keep forget =
      (Matrix.of fun k f => m (comb k f)) * (Matrix.of fun k f => m (comb k f))ᴴ := by
  ext a b
  rw [marg_eq _ keep forget comb h1 h2]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma vn_pure_swap {K F : Type*} [Fintype K] [Fintype F] {_i1 : DecidableEq K} {_i2 : DecidableEq F}
    (W : Matrix K F ℂ) :
    vnEntropy (W * Wᴴ) = vnEntropy (Wᵀ * (Wᵀ)ᴴ) := by
  have hA : (W * Wᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self W
  have hB : (Wᵀ * (Wᵀ)ᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  apply vn_eq_of_charpoly _ _ hA hB
  have h1 := Matrix.charpoly_mul_comm' W Wᴴ
  have h2 : (Wᵀ * (Wᵀ)ᴴ) = (Wᴴ * W)ᵀ := by
    rw [Matrix.transpose_mul]
    congr 1
  rw [h2, Matrix.charpoly_transpose]
  rw [mul_comm, h1, mul_comm]

end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20 TucciCIT
open scoped ComplexOrder

lemma meta_marg {X Y K F : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype K] [Fintype F] (ψ : Matrix X Y ℂ)
    (keep : (X × Y) × X × Y → K) (forget : (X × Y) × X × Y → F) (comb : K → F → (X × Y) × X × Y)
    (h1 : ∀ x, comb (keep x) (forget x) = x)
    (h2 : ∀ k f, keep (comb k f) = k ∧ forget (comb k f) = f) :
    redistributionMarginal (metaDensity ψ) keep forget =
      (Matrix.of fun k f => metaAmplitude ψ (comb k f)) *
        (Matrix.of fun k f => metaAmplitude ψ (comb k f))ᴴ :=
  marg_W (metaAmplitude ψ) keep forget comb h1 h2

lemma meta_swap {X Y K F : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype K] [Fintype F] (ψ : Matrix X Y ℂ)
    (keep1 : (X × Y) × X × Y → K) (forget1 : (X × Y) × X × Y → F)
    (comb1 : K → F → (X × Y) × X × Y)
    (keep2 : (X × Y) × X × Y → F) (forget2 : (X × Y) × X × Y → K)
    (comb2 : F → K → (X × Y) × X × Y)
    (h1 : ∀ x, comb1 (keep1 x) (forget1 x) = x)
    (h2 : ∀ k f, keep1 (comb1 k f) = k ∧ forget1 (comb1 k f) = f)
    (h1' : ∀ x, comb2 (keep2 x) (forget2 x) = x)
    (h2' : ∀ k f, keep2 (comb2 k f) = k ∧ forget2 (comb2 k f) = f)
    (hc : ∀ k f, comb1 k f = comb2 f k) :
    subsystemEntropy (metaDensity ψ) keep1 forget1 = subsystemEntropy (metaDensity ψ) keep2 forget2 := by
  unfold subsystemEntropy
  rw [meta_marg ψ keep1 forget1 comb1 h1 h2, meta_marg ψ keep2 forget2 comb2 h1' h2',
    vn_pure_swap]
  have hT : (Matrix.of fun k f => metaAmplitude ψ (comb1 k f))ᵀ =
      Matrix.of fun f k => metaAmplitude ψ (comb2 f k) := by
    ext f k; simp [hc]
  rw [hT]

lemma sumsq_meta {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) : ∑ j, ‖metaAmplitude ψ j‖ ^ 2 = ∑ x, ∑ y, ‖ψ x y‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ p : X × Y, ∑ e : X × Y, ‖metaAmplitude ψ (e, p)‖ ^ 2 = ‖ψ p.1 p.2‖ ^ 2 := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp [metaAmplitude]
    · intro e _ he; simp [metaAmplitude, he]
    · simp
  simp_rw [this]
  rw [Fintype.sum_prod_type]

lemma meta_vn {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) (hψ : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) :
    vnEntropy (metaDensity ψ) = 0 := by
  set W : Matrix ((X × Y) × X × Y) Unit ℂ := Matrix.of fun i _ => metaAmplitude ψ i with hW
  have h1 : metaDensity ψ = W * Wᴴ := by
    ext i j; simp [hW, metaDensity, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hs : (Wᴴ * W) = (1 : Matrix Unit Unit ℂ) := by
    ext u v
    simp only [hW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have e1 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    simp_rw [e1]
    rw [← Complex.ofReal_sum, sumsq_meta, hψ]
    simp
  have hA : (W * Wᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self W
  have hB : (1 : Matrix Unit Unit ℂ).IsHermitian := Matrix.isHermitian_one
  have key : vnEntropy (W * Wᴴ) = vnEntropy (1 : Matrix Unit Unit ℂ) := by
    apply vn_eq_of_charpoly _ _ hA hB
    have := Matrix.charpoly_mul_comm' W Wᴴ
    rw [mul_comm, this, hs, mul_comm]
  rw [h1, key]
  have := vn_diagonal (fun _ : Unit => (1 : ℝ))
  have h3 : (diagonal fun _ : Unit => (((1 : ℝ)) : ℂ)) = (1 : Matrix Unit Unit ℂ) := by simp
  rw [h3] at this
  have h4 : vnEntropy (1 : Matrix Unit Unit ℂ) * Real.log 2 = 0 := by
    rw [this]; simp [Real.negMulLog]
  have hl : Real.log 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp h4).resolve_right hl

end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20 TucciCIT
open scoped ComplexOrder

lemma meta_dx {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    redistributionMarginal (metaDensity ψ) (fun p => p.2.1) (fun p => (p.1, p.2.2)) =
      diagonal fun a => (((∑ y, ‖ψ a y‖ ^ 2 : ℝ)) : ℂ) := by
  rw [meta_marg ψ _ _ (fun a f => (f.1, a, f.2)) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩)]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have key : ∀ (e : X × Y) (y : Y), metaAmplitude ψ (e, a, y) * star (metaAmplitude ψ (e, b, y)) =
      if e = (a, y) ∧ a = b then ((‖ψ a y‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro e y
    by_cases h1 : e = (a, y)
    · by_cases h2 : a = b
      · subst h1; subst h2
        simp [metaAmplitude, Complex.mul_conj']
      · have : ¬ e = (b, y) := by rintro rfl; simp at h1; exact h2 h1.symm
        simp [metaAmplitude, h1, h2, this]
    · simp [metaAmplitude, h1]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [key]
  by_cases h : a = b
  · subst h; simp
  · simp [h]


lemma meta_dy {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    redistributionMarginal (metaDensity ψ) (fun p => p.2.2) (fun p => (p.1, p.2.1)) =
      diagonal fun b => (((∑ x, ‖ψ x b‖ ^ 2 : ℝ)) : ℂ) := by
  rw [meta_marg ψ _ _ (fun b f => (f.1, f.2, b)) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩)]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have key : ∀ (e : X × Y) (x : X), metaAmplitude ψ (e, x, a) * star (metaAmplitude ψ (e, x, b)) =
      if e = (x, a) ∧ a = b then ((‖ψ x a‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro e x
    by_cases h1 : e = (x, a)
    · by_cases h2 : a = b
      · subst h1; subst h2
        simp [metaAmplitude, Complex.mul_conj']
      · have : ¬ e = (x, b) := by rintro rfl; simp at h1; exact h2 h1.symm
        simp [metaAmplitude, h1, h2]
    · simp [metaAmplitude, h1]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [key]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

lemma meta_de {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    redistributionMarginal (metaDensity ψ) (fun p => p.1) (fun p => p.2) =
      diagonal fun a : X × Y => (((‖ψ a.1 a.2‖ ^ 2 : ℝ)) : ℂ) := by
  rw [meta_marg ψ _ _ (fun a f => (a, f)) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩)]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have key : ∀ f : X × Y, metaAmplitude ψ (a, f) * star (metaAmplitude ψ (b, f)) =
      if f = a ∧ a = b then ((‖ψ a.1 a.2‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro f
    by_cases h1 : a = f
    · subst h1
      by_cases h2 : a = b
      · subst h2
        simp [metaAmplitude, Complex.mul_conj']
      · simp [metaAmplitude, h2, Ne.symm h2]
    · have h2 : ¬ f = a := fun h => h1 h.symm
      simp [metaAmplitude, h1, h2]
  simp_rw [key]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

lemma meta_dxy {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    redistributionMarginal (metaDensity ψ) (fun p => p.2) (fun p => p.1) =
      diagonal fun a : X × Y => (((‖ψ a.1 a.2‖ ^ 2 : ℝ)) : ℂ) := by
  rw [meta_marg ψ _ _ (fun a f => (f, a)) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩)]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have key : ∀ f : X × Y, metaAmplitude ψ (f, a) * star (metaAmplitude ψ (f, b)) =
      if f = a ∧ a = b then ((‖ψ a.1 a.2‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro f
    by_cases h1 : f = a
    · by_cases h2 : a = b
      · subst h1; subst h2
        simp [metaAmplitude, Complex.mul_conj']
      · have : ¬ f = b := by rintro rfl; exact h2 h1.symm
        simp [metaAmplitude, h1, h2, this]
    · simp [metaAmplitude, h1]
  simp_rw [key]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20 TucciCIT
open scoped ComplexOrder

lemma ent_diag_marg {K : Type*} [Fintype K] {i1 i2 : DecidableEq K} (M : Matrix K K ℂ) (d : K → ℝ)
    (h : M = @diagonal K ℂ i2 _ fun i => ((d i : ℝ) : ℂ)) :
    @vnEntropy K _ i1 M * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have : i1 = i2 := Subsingleton.elim _ _
  subst this
  rw [h]; exact vn_diagonal d

lemma mi_formula {X Y : Type*} [Fintype X] [Fintype Y] (P : X × Y → ℝ) (hP : ∀ p, 0 ≤ P p) :
    mutualInfoBits P * Real.log 2 =
      ∑ x, Real.negMulLog (∑ y, P (x, y)) + ∑ y, Real.negMulLog (∑ x, P (x, y)) -
        ∑ x, ∑ y, Real.negMulLog (P (x, y)) := by
  have hl : Real.log 2 ≠ 0 := by positivity
  have term : ∀ a b, P (a, b) * Real.logb 2 (P (a, b) / ((∑ b', P (a, b')) * (∑ a', P (a', b)))) *
      Real.log 2 = -Real.negMulLog (P (a, b)) - P (a, b) * Real.log (∑ b', P (a, b')) -
        P (a, b) * Real.log (∑ a', P (a', b)) := by
    intro a b
    by_cases h0 : P (a, b) = 0
    · simp [h0]
    · have hp : 0 < P (a, b) := lt_of_le_of_ne (hP _) (Ne.symm h0)
      have hr : P (a, b) ≤ ∑ b', P (a, b') :=
        Finset.single_le_sum (f := fun b' => P (a, b')) (fun b' _ => hP _) (Finset.mem_univ b)
      have hc : P (a, b) ≤ ∑ a', P (a', b) :=
        Finset.single_le_sum (f := fun a' => P (a', b)) (fun a' _ => hP _) (Finset.mem_univ a)
      have hr0 : 0 < ∑ b', P (a, b') := lt_of_lt_of_le hp hr
      have hc0 : 0 < ∑ a', P (a', b) := lt_of_lt_of_le hp hc
      rw [mul_assoc, Real.logb, div_mul_cancel₀ _ hl, Real.log_div hp.ne' (mul_pos hr0 hc0).ne',
        Real.log_mul hr0.ne' hc0.ne']
      simp only [Real.negMulLog]; ring
  unfold mutualInfoBits
  conv_lhs => rw [Finset.sum_mul]; enter [2, a]; rw [Finset.sum_mul]
  simp only [term]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have e1 : ∑ a, ∑ b, P (a, b) * Real.log (∑ b', P (a, b')) =
      -∑ x, Real.negMulLog (∑ y, P (x, y)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul]; simp [Real.negMulLog]
  have e2 : ∑ a, ∑ b, P (a, b) * Real.log (∑ a', P (a', b)) =
      -∑ y, Real.negMulLog (∑ x, P (x, y)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]; simp [Real.negMulLog]
  rw [e1, e2]; ring

end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20 TucciCIT
open scoped ComplexOrder

lemma meta_45 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) (hψ : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) :
    subsystemEntropy (metaDensity ψ) (fun p => (p.1, p.2.1)) (fun p => p.2.2) =
        subsystemEntropy (metaDensity ψ) (fun p => p.2.2) (fun p => (p.1, p.2.1)) ∧
      subsystemEntropy (metaDensity ψ) (fun p => (p.1, p.2.2)) (fun p => p.2.1) =
        subsystemEntropy (metaDensity ψ) (fun p => p.2.1) (fun p => (p.1, p.2.2)) ∧
      vnEntropy (metaDensity ψ) = 0 ∧
      subsystemEntropy (metaDensity ψ) (fun p => p.1) (fun p => p.2) =
        subsystemEntropy (metaDensity ψ) (fun p => p.2) (fun p => p.1) := by
  refine ⟨?_, ?_, meta_vn ψ hψ, ?_⟩
  · exact meta_swap ψ _ _ (fun k f => (k.1, k.2, f)) _ _ (fun f k => (k.1, k.2, f))
      (fun x => rfl) (fun k f => ⟨rfl, rfl⟩) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩) (fun k f => rfl)
  · exact meta_swap ψ _ _ (fun k f => (k.1, f, k.2)) _ _ (fun f k => (k.1, f, k.2))
      (fun x => rfl) (fun k f => ⟨rfl, rfl⟩) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩) (fun k f => rfl)
  · unfold subsystemEntropy
    rw [meta_de ψ, meta_dxy ψ]

lemma val_x {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    subsystemEntropy (metaDensity ψ) (fun p => p.2.1) (fun p => (p.1, p.2.2)) * Real.log 2 =
      ∑ a, Real.negMulLog (∑ y, ‖ψ a y‖ ^ 2) := by
  unfold subsystemEntropy
  exact ent_diag_marg _ _ (meta_dx ψ)

lemma val_y {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    subsystemEntropy (metaDensity ψ) (fun p => p.2.2) (fun p => (p.1, p.2.1)) * Real.log 2 =
      ∑ b, Real.negMulLog (∑ x, ‖ψ x b‖ ^ 2) := by
  unfold subsystemEntropy
  exact ent_diag_marg _ _ (meta_dy ψ)

lemma val_e {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    subsystemEntropy (metaDensity ψ) (fun p => p.1) (fun p => p.2) * Real.log 2 =
      ∑ x, ∑ y, Real.negMulLog (‖ψ x y‖ ^ 2) := by
  unfold subsystemEntropy
  rw [ent_diag_marg _ _ (meta_de ψ), Fintype.sum_prod_type]

lemma val_xy {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) :
    subsystemEntropy (metaDensity ψ) (fun p => p.2) (fun p => p.1) * Real.log 2 =
      ∑ x, ∑ y, Real.negMulLog (‖ψ x y‖ ^ 2) := by
  unfold subsystemEntropy
  rw [ent_diag_marg _ _ (meta_dxy ψ), Fintype.sum_prod_type]

lemma mi_eq {X Y : Type*} [Fintype X] [Fintype Y] (ψ : Matrix X Y ℂ) :
    mutualInfoBits (fun p : X × Y => ‖ψ p.1 p.2‖ ^ 2) * Real.log 2 =
      ∑ x, Real.negMulLog (∑ y, ‖ψ x y‖ ^ 2) + ∑ y, Real.negMulLog (∑ x, ‖ψ x y‖ ^ 2) -
        ∑ x, ∑ y, Real.negMulLog (‖ψ x y‖ ^ 2) :=
  mi_formula (fun p : X × Y => ‖ψ p.1 p.2‖ ^ 2) (fun p => by positivity)

lemma st_eq_mi {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) (hψ : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) :
    sTanglement (metaDensity ψ) = mutualInfoBits (fun p : X × Y => ‖ψ p.1 p.2‖ ^ 2) := by
  have hl : Real.log 2 ≠ 0 := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := meta_45 ψ hψ
  apply mul_right_cancel₀ hl
  rw [mi_eq]
  unfold sTanglement
  rw [h1, h2, h3]
  have a := val_x ψ
  have b := val_y ψ
  have c := val_e ψ
  have e : (subsystemEntropy (metaDensity ψ) (fun p => p.2.2) (fun p => (p.1, p.2.1)) -
      subsystemEntropy (metaDensity ψ) (fun p => p.1) (fun p => p.2)) +
      (subsystemEntropy (metaDensity ψ) (fun p => p.2.1) (fun p => (p.1, p.2.2)) -
      subsystemEntropy (metaDensity ψ) (fun p => p.1) (fun p => p.2)) -
      (0 - subsystemEntropy (metaDensity ψ) (fun p => p.1) (fun p => p.2)) =
      subsystemEntropy (metaDensity ψ) (fun p => p.2.2) (fun p => (p.1, p.2.1)) +
      subsystemEntropy (metaDensity ψ) (fun p => p.2.1) (fun p => (p.1, p.2.2)) -
      subsystemEntropy (metaDensity ψ) (fun p => p.1) (fun p => p.2) := by ring
  rw [e, sub_mul, add_mul, a, b, c]
  ring

end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20 TucciCIT
open scoped ComplexOrder

lemma diag_marg_fst {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : X × Y → ℝ) :
    redistributionMarginal (diagonal fun a : X × Y => ((P a : ℝ) : ℂ)) Prod.fst Prod.snd =
      diagonal fun x => ((∑ y, P (x, y) : ℝ) : ℂ) := by
  ext a b
  rw [marg_eq _ _ _ (fun a y => (a, y)) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩)]
  by_cases h : a = b
  · subst h; simp [Matrix.diagonal_apply]
  · simp [Matrix.diagonal_apply, h]

lemma diag_marg_snd {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : X × Y → ℝ) :
    redistributionMarginal (diagonal fun a : X × Y => ((P a : ℝ) : ℂ)) Prod.snd Prod.fst =
      diagonal fun y => ((∑ x, P (x, y) : ℝ) : ℂ) := by
  ext a b
  rw [marg_eq _ _ _ (fun a x => (x, a)) (fun x => rfl) (fun k f => ⟨rfl, rfl⟩)]
  by_cases h : a = b
  · subst h; simp [Matrix.diagonal_apply]
  · simp [Matrix.diagonal_apply, h]

lemma eq46 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) (hψ : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) :
    sTanglement (metaDensity ψ) =
        subsystemEntropy (metaDensity ψ) (fun p => p.2.1) (fun p => (p.1, p.2.2)) +
          subsystemEntropy (metaDensity ψ) (fun p => p.2.2) (fun p => (p.1, p.2.1)) -
          subsystemEntropy (metaDensity ψ) (fun p => p.2) (fun p => p.1) ∧
      subsystemEntropy (metaDensity ψ) (fun p => p.2.1) (fun p => (p.1, p.2.2)) +
          subsystemEntropy (metaDensity ψ) (fun p => p.2.2) (fun p => (p.1, p.2.1)) -
          subsystemEntropy (metaDensity ψ) (fun p => p.2) (fun p => p.1) =
        subsystemEntropy (redistributionMarginal (metaDensity ψ) (fun p => p.2) (fun p => p.1))
            Prod.fst Prod.snd +
          subsystemEntropy (redistributionMarginal (metaDensity ψ) (fun p => p.2) (fun p => p.1))
            Prod.snd Prod.fst -
          vnEntropy (redistributionMarginal (metaDensity ψ) (fun p => p.2) (fun p => p.1)) := by
  have hl : Real.log 2 ≠ 0 := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := meta_45 ψ hψ
  constructor
  · unfold sTanglement
    rw [h1, h2, h3, h4]; ring
  · apply mul_right_cancel₀ hl
    have hρ := meta_dxy ψ
    have a := val_x ψ
    have b := val_y ψ
    have c := val_xy ψ
    simp only [add_mul, sub_mul]
    rw [a, b, c]
    unfold subsystemEntropy
    rw [hρ, diag_marg_fst (fun a : X × Y => ‖ψ a.1 a.2‖ ^ 2),
      diag_marg_snd (fun a : X × Y => ‖ψ a.1 a.2‖ ^ 2)]
    simp only [add_mul, sub_mul]
    rw [ent_diag_marg _ _ rfl, ent_diag_marg _ _ rfl, ent_diag_marg _ _ rfl,
      Fintype.sum_prod_type]

end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20 TucciCIT
open scoped ComplexOrder

lemma vn_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] (X V : Matrix n n ℂ)
    (hX : X.IsHermitian) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    vnEntropy (V * X * Vᴴ) = vnEntropy X := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := (hX.eigenvectorUnitary).2
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  rw [vn_mul_log X hX]
  have hVU : V * U ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ hV hU
  refine vn_decomp _ (V * U) hVU (fun i => hX.eigenvalues i) ?_
  conv_lhs => rw [hXd]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

lemma ef_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (ψ : Matrix X Y ℂ) :
    entanglementOfFormation ψ = vnEntropy (ψ * ψᴴ) := by
  unfold entanglementOfFormation subsystemEntropy
  rw [marg_W (fun p : X × Y => ψ p.1 p.2) Prod.fst Prod.snd (fun a y => (a, y)) (fun x => rfl)
    (fun k f => ⟨rfl, rfl⟩)]
  congr

lemma ef_unitary {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) (U : Matrix.unitaryGroup X ℂ) (V : Matrix.unitaryGroup Y ℂ) :
    entanglementOfFormation ((U : Matrix X X ℂ) * ψ * (V : Matrix Y Y ℂ)ᴴ) =
      entanglementOfFormation ψ := by
  rw [ef_eq, ef_eq]
  have hV : (V : Matrix Y Y ℂ)ᴴ * (V : Matrix Y Y ℂ) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 V.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have h : ((U : Matrix X X ℂ) * ψ * (V : Matrix Y Y ℂ)ᴴ) * ((U : Matrix X X ℂ) * ψ * (V : Matrix Y Y ℂ)ᴴ)ᴴ =
      (U : Matrix X X ℂ) * (ψ * ψᴴ) * (U : Matrix X X ℂ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix Y Y ℂ)ᴴ, hV, Matrix.one_mul]
  rw [h]
  exact vn_unitary_conj _ _ (Matrix.isHermitian_mul_conjTranspose_self ψ) U.2

end P2MAux
namespace P2MAux
open Matrix QAlgorithms.Papers.Independent.Gap48.P20 TucciCIT
open scoped ComplexOrder

lemma psi_psiH_diag {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ↪ Y) (ψ : Matrix X Y ℂ) (hdiag : ∀ x y, y ≠ e x → ψ x y = 0) :
    ψ * ψᴴ = diagonal fun x => ((‖ψ x (e x)‖ ^ 2 : ℝ) : ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (e a)]
  · by_cases h : a = b
    · subst h; simp [Complex.mul_conj']
    · have : ψ b (e a) = 0 := hdiag b (e a) (fun h' => h (e.injective h'))
      simp [h, this]
  · intro y _ hy; simp [hdiag a y hy]
  · simp

lemma ef_diag {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ↪ Y) (ψ : Matrix X Y ℂ) (hdiag : ∀ x y, y ≠ e x → ψ x y = 0) :
    entanglementOfFormation ψ * Real.log 2 = ∑ x, Real.negMulLog (‖ψ x (e x)‖ ^ 2) := by
  rw [ef_eq, psi_psiH_diag e ψ hdiag]
  exact vn_diagonal _

lemma st_diag {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ↪ Y) (ψ : Matrix X Y ℂ) (hψ : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1)
    (hdiag : ∀ x y, y ≠ e x → ψ x y = 0) :
    sTanglement (metaDensity ψ) = entanglementOfFormation ψ := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  rw [st_eq_mi ψ hψ, mi_eq, ef_diag e ψ hdiag]
  have h1 : ∀ x, ∑ y, ‖ψ x y‖ ^ 2 = ‖ψ x (e x)‖ ^ 2 := by
    intro x
    rw [Finset.sum_eq_single (e x)]
    · intro y _ hy; simp [hdiag x y hy]
    · simp
  have h2 : ∀ x, ∑ y, Real.negMulLog (‖ψ x y‖ ^ 2) = Real.negMulLog (‖ψ x (e x)‖ ^ 2) := by
    intro x
    rw [Finset.sum_eq_single (e x)]
    · intro y _ hy; simp [hdiag x y hy]
    · simp
  have h3 : ∀ y, ∑ x, ‖ψ x y‖ ^ 2 = ∑ x, if y = e x then ‖ψ x (e x)‖ ^ 2 else 0 := by
    intro y
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : y = e x
    · subst h; simp
    · simp [h, hdiag x y h]
  have h4 : ∑ y, Real.negMulLog (∑ x, ‖ψ x y‖ ^ 2) = ∑ x, Real.negMulLog (‖ψ x (e x)‖ ^ 2) := by
    set f : Y → ℝ := fun y => Real.negMulLog (∑ x, ‖ψ x y‖ ^ 2) with hf
    have hfe : ∀ x, f (e x) = Real.negMulLog (‖ψ x (e x)‖ ^ 2) := by
      intro x
      simp only [hf, h3]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; have : e x ≠ e x' := fun h => hx' (e.injective h).symm
        simp [this]
      · simp
    have : ∑ y, f y = ∑ y ∈ Finset.univ.image e, f y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have : ∀ x, ψ x y = 0 := by
        intro x; apply hdiag; intro h; exact hy (Finset.mem_image.2 ⟨x, Finset.mem_univ _, h.symm⟩)
      simp [hf, this]
    rw [this, Finset.sum_image (fun a _ b _ h => e.injective h)]
    exact Finset.sum_congr rfl fun x _ => hfe x
  simp_rw [h1, h2]
  rw [h4]; ring

end P2MAux

open scoped Matrix

open TucciCIT P2MAux in
theorem solution {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    (∀ (ψ : Matrix X Y ℂ) (U : Matrix.unitaryGroup X ℂ) (V : Matrix.unitaryGroup Y ℂ),
      entanglementOfFormation ((U : Matrix X X ℂ) * ψ * (V : Matrix Y Y ℂ)ᴴ) =
        entanglementOfFormation ψ) ∧
    ∀ (e : X ↪ Y) (p : X → ℝ), (∀ x, 0 ≤ p x) →
      entanglementOfFormation
          (Matrix.of fun x y => if y = e x then ((Real.sqrt (p x) : ℝ) : ℂ) else 0) =
        -∑ x, p x * Real.logb 2 (p x) := by
  refine ⟨fun ψ U V => ef_unitary ψ U V, ?_⟩
  intro e p hp
  have hl : Real.log 2 ≠ 0 := by positivity
  have hd : ∀ x y, y ≠ e x → (Matrix.of fun x y => if y = e x then ((Real.sqrt (p x) : ℝ) : ℂ) else 0) x y = 0 := by
    intro x y hy; simp [hy]
  apply mul_right_cancel₀ hl
  rw [ef_diag e _ hd, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.of_apply, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (hp x), Real.negMulLog, Real.logb, mul_assoc, div_mul_cancel₀ _ hl]
  ring
