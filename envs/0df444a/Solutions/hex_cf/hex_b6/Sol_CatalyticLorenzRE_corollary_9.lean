-- Prove2me | solution 1 for CatalyticLorenzRE.corollary_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:01:18.902606+00:00
-- url     : https://prove2.me/submissions/81f79835-a67d-4020-ba84-433af236599e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Theorems.hex_18.hex_27.Thm_CatalyticLorenzRE_eq_31
import Theorems.hex_84.hex_d6.Thm_CatalyticLorenzRE_eq_25
import Theorems.hex_39.hex_cf.Thm_CatalyticLorenzRE_lemma_14
import Theorems.hex_50.hex_d8.Thm_CatalyticLorenzRE_lemma_15
import Theorems.hex_29.hex_2f.Thm_CatalyticLorenzRE_theorem_7

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

open CatalyticLorenzRE

namespace T7

section cfcdiag
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma diag_mem_spectrum (v : ι → ℝ) (i : ι) :
    v i ∈ spectrum ℝ (diagonal (fun j => (v j : ℂ))) := by
  apply spectrum.of_algebraMap_mem ℂ
  rw [spectrum_diagonal]
  exact ⟨i, rfl⟩

noncomputable def diagAux (v : ι → ℝ) :
    C(spectrum ℝ (diagonal (fun j => (v j : ℂ))), ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ where
  toFun g := diagonal (fun i => ((g ⟨v i, diag_mem_spectrum v i⟩ : ℝ) : ℂ))
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by simp [diagonal_mul_diagonal]
  map_add' f g := by simp [diagonal_add]
  commutes' r := by simp [Matrix.algebraMap_eq_diagonal]
  map_star' f := by
    simp only [star_trivial, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp

lemma cfc_diag (v : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun j => (v j : ℂ))) = diagonal (fun j => ((f (v j) : ℝ) : ℂ)) := by
  have hA : IsSelfAdjoint (diagonal (fun j => (v j : ℂ))) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext j; simp
  have h0 : FiniteDimensional ℝ C(spectrum ℝ (diagonal (fun j => (v j : ℂ))), ℝ) :=
    FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℝ (M := ℝ)) DFunLike.coe_injective
  have hcont : Continuous (diagAux v) :=
    LinearMap.continuous_of_finiteDimensional (diagAux v).toLinearMap
  have hid : diagAux v (.restrict (spectrum ℝ _) (.id ℝ)) = diagonal (fun j => (v j : ℂ)) := rfl
  have := cfcHom_eq_of_continuous_of_map_id hA (diagAux v) hcont hid
  rw [cfc_apply f _ hA (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop), this]
  rfl

end cfcdiag

lemma umegaki_binary (t : ℝ) :
    umegaki (CPair.binary t).toPair = -Real.logb 2 t := by
  unfold umegaki CPair.toPair CPair.binary
  simp only
  rw [cfc_diag, cfc_diag, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal,
    trace_diagonal]
  simp [Fin.sum_univ_two, Real.logb]
  ring

section klein
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma klein_scalar (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases hp.lt_or_eq with hp | hp
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne', inv_div] at h
    have h2 := mul_le_mul_of_nonneg_left h hp.le
    have e : p * (1 - q / p) = p - q := by field_simp
    rw [e] at h2
    linarith
  · subst hp; simp; linarith

lemma herm_conj_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma herm_cfc_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

end klein

section klein2
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma unit_mul_star (U : unitary (Matrix ι ι ℂ)) :
    (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.mul_star_self_of_mem U.2

lemma unit_star_mul (U : unitary (Matrix ι ι ℂ)) :
    star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.star_mul_self_of_mem U.2

lemma trace_conj_conj (U V : Matrix ι ι ℂ) (a b : ι → ℂ) :
    (U * diagonal a * star U * (V * diagonal b * star V)).trace =
      ∑ i, ∑ j, a i * b j * ((star U * V) i j * star ((star U * V) i j)) := by
  have e : (U * diagonal a * star U * (V * diagonal b * star V)).trace =
      (diagonal a * (star U * V) * diagonal b * star (star U * V)).trace := by
    rw [star_mul, star_star]
    rw [show U * diagonal a * star U * (V * diagonal b * star V) =
      U * (diagonal a * star U * V * diagonal b * star V) by simp only [mul_assoc]]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  generalize star U * V = W
  rw [trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diag_apply, mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_diagonal, diagonal_mul, star_apply]
  ring

lemma trace_conj_self (U : Matrix ι ι ℂ) (hU : star U * U = 1) (a b : ι → ℂ) :
    (U * diagonal a * star U * (U * diagonal b * star U)).trace = ∑ i, a i * b i := by
  have e : (U * diagonal a * star U * (U * diagonal b * star U)).trace =
      (diagonal a * (star U * U) * diagonal b * (star U * U)).trace := by
    rw [show U * diagonal a * star U * (U * diagonal b * star U) =
      U * (diagonal a * star U * U * diagonal b * star U) by simp only [mul_assoc]]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  rw [e, hU, mul_one, mul_one, diagonal_mul_diagonal, trace_diagonal]

/-- trace of `ρ log ρ` -/
lemma trace_self_log {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (ρ * cfc Real.log ρ).trace =
      ∑ i, ((hρ.eigenvalues i * Real.log (hρ.eigenvalues i) : ℝ) : ℂ) := by
  have e1 := herm_conj_eq hρ
  rw [herm_cfc_eq hρ]
  have hU := unit_star_mul hρ.eigenvectorUnitary
  rw [show ρ * ((hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)) =
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      ((hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)) by rw [← e1]]
  rw [trace_conj_self _ hU]
  push_cast; rfl

/-- trace of `ρ log σ` -/
lemma trace_cross_log {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (ρ * cfc Real.log σ).trace =
      ∑ i, ∑ j, ((hρ.eigenvalues i * Real.log (hσ.eigenvalues j) *
        Complex.normSq ((star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
          (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) i j) : ℝ) : ℂ) := by
  have e1 := herm_conj_eq hρ
  rw [herm_cfc_eq hσ]
  rw [show ρ * ((hσ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hσ.eigenvalues i) : ℂ)) *
      star (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) =
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      ((hσ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hσ.eigenvalues i) : ℂ)) *
      star (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) by rw [← e1]]
  rw [trace_conj_conj]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [RCLike.star_def, Complex.mul_conj]
  push_cast; ring

end klein2

section klein3
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma supp_quad_zero {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hsupp : SuppLE ρ σ) (v : ι → ℂ) (hv : σ *ᵥ v = 0) : star v ⬝ᵥ (ρ *ᵥ v) = 0 := by
  have hmem : ρ *ᵥ v ∈ LinearMap.range σ.mulVecLin :=
    hsupp (LinearMap.mem_range.mpr ⟨v, rfl⟩)
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmem
  rw [Matrix.mulVecLin_apply] at hu
  rw [← hu, dotProduct_mulVec]
  have : star v ᵥ* σ = 0 := by
    have h1 := star_mulVec σ v
    rw [hσ.eq, hv, star_zero] at h1
    exact h1.symm
  rw [this, zero_dotProduct]

lemma unit_row_sum (W : Matrix ι ι ℂ) (hW : W * star W = 1) (i : ι) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun hW i) i
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∑ j, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_apply, RCLike.star_def, Complex.mul_conj]
  exact_mod_cast h2

lemma unit_col_sum (W : Matrix ι ι ℂ) (hW : star W * W = 1) (j : ι) :
    ∑ i, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun hW j) j
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∑ i, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_apply, RCLike.star_def, mul_comm, Complex.mul_conj]
  exact_mod_cast h2

/-- Klein's inequality `Tr ρ log σ ≤ Tr ρ log ρ` for states with `supp ρ ⊆ supp σ`. -/
theorem klein {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρt : ρ.trace = 1) (hσt : σ.trace = 1) (hsupp : SuppLE ρ σ) :
    (ρ * cfc Real.log σ).trace.re ≤ (ρ * cfc Real.log ρ).trace.re := by
  rw [trace_self_log hρ.1, trace_cross_log hρ.1 hσ.1]
  simp only [Complex.re_sum, Complex.ofReal_re]
  have hp0 : ∀ i, 0 ≤ hρ.1.eigenvalues i := hρ.eigenvalues_nonneg
  have hq0 : ∀ j, 0 ≤ hσ.1.eigenvalues j := hσ.eigenvalues_nonneg
  have hpsum : ∑ i, hρ.1.eigenvalues i = 1 := by
    have h := hρ.1.trace_eq_sum_eigenvalues
    rw [hρt] at h
    have h2 : ((∑ i, hρ.1.eigenvalues i : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast h2
  have hqsum : ∑ j, hσ.1.eigenvalues j = 1 := by
    have h := hσ.1.trace_eq_sum_eigenvalues
    rw [hσt] at h
    have h2 : ((∑ j, hσ.1.eigenvalues j : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast h2
  have hUu := unit_star_mul hρ.1.eigenvectorUnitary
  have hUu' := unit_mul_star hρ.1.eigenvectorUnitary
  have hVu := unit_star_mul hσ.1.eigenvectorUnitary
  have hVu' := unit_mul_star hσ.1.eigenvectorUnitary
  have eρ := herm_conj_eq hρ.1
  have eσ := herm_conj_eq hσ.1
  generalize (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ) = U at hUu hUu' eρ ⊢
  generalize (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) = V at hVu hVu' eσ ⊢
  generalize hρ.1.eigenvalues = p at hp0 hpsum eρ ⊢
  generalize hσ.1.eigenvalues = q at hq0 hqsum eσ ⊢
  have hWW : (star U * V) * star (star U * V) = 1 := by
    rw [star_mul, star_star]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by simp only [mul_assoc]
      _ = 1 := by rw [hVu', mul_one, hUu]
  have hWW' : star (star U * V) * (star U * V) = 1 := by
    rw [star_mul, star_star]
    calc star V * U * (star U * V) = star V * (U * star U) * V := by simp only [mul_assoc]
      _ = 1 := by rw [hUu', mul_one, hVu]
  generalize hW : star U * V = W at hWW hWW' ⊢
  have hrow := unit_row_sum W hWW
  have hcol := unit_col_sum W hWW'
  -- support: columns of `W` at zero eigenvalues of `σ`
  have hsup : ∀ j, q j = 0 → ∀ i, p i * Complex.normSq (W i j) = 0 := by
    intro j hqj
    have hv : σ *ᵥ (fun k => V k j) = 0 := by
      have h1 : σ * V = V * diagonal (fun i => (q i : ℂ)) := by
        rw [eσ]
        calc V * diagonal (fun i => (q i : ℂ)) * star V * V
            = V * diagonal (fun i => (q i : ℂ)) * (star V * V) := by simp only [mul_assoc]
          _ = _ := by rw [hVu, mul_one]
      funext k
      have h2 := congrFun (congrFun h1 k) j
      rw [mul_diagonal, hqj, mul_apply] at h2
      simp only [Complex.ofReal_zero, mul_zero] at h2
      simpa [mulVec, dotProduct] using h2
    have hq := supp_quad_zero hρ.1 hσ.1 hsupp _ hv
    have e2 : star V * ρ * V = star W * diagonal (fun i => (p i : ℂ)) * W := by
      rw [← hW, star_mul, star_star, eρ]; simp only [mul_assoc]
    have e3 : star (fun k => V k j) ⬝ᵥ (ρ *ᵥ (fun k => V k j)) = (star V * ρ * V) j j := by
      simp only [dotProduct, mulVec, mul_apply, star_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have e4 : (star W * diagonal (fun i => (p i : ℂ)) * W) j j =
        ∑ i, ((p i * Complex.normSq (W i j) : ℝ) : ℂ) := by
      rw [mul_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_diagonal, star_apply, RCLike.star_def]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [e3, e2, e4] at hq
    have hq' : ∑ i, p i * Complex.normSq (W i j) = 0 := by exact_mod_cast hq
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp0 i)
      (Complex.normSq_nonneg _))).mp hq' i (Finset.mem_univ _)
  have hterm : ∀ i j, Complex.normSq (W i j) * (p i - q j) ≤
      Complex.normSq (W i j) * (p i * Real.log (p i) - p i * Real.log (q j)) := by
    intro i j
    rcases (hq0 j).lt_or_eq with hqpos | hqz
    · exact mul_le_mul_of_nonneg_left (klein_scalar _ _ (hp0 i) hqpos) (Complex.normSq_nonneg _)
    · have h := hsup j hqz.symm i
      rw [← hqz]
      simp only [Real.log_zero, mul_zero, sub_zero]
      have e : Complex.normSq (W i j) * (p i * Real.log (p i)) =
          (p i * Complex.normSq (W i j)) * Real.log (p i) := by ring
      rw [e, h, zero_mul]
      linarith
  have e1 : ∑ i, ∑ j, Complex.normSq (W i j) * p i = 1 := by
    rw [← hpsum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow i, one_mul]
  have e2 : ∑ i, ∑ j, Complex.normSq (W i j) * q j = 1 := by
    rw [Finset.sum_comm, ← hqsum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, hcol j, one_mul]
  have e3 : ∑ i, p i * Real.log (p i) =
      ∑ i, ∑ j, Complex.normSq (W i j) * (p i * Real.log (p i)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow i, one_mul]
  have e4 : ∑ i, ∑ j, Complex.normSq (W i j) * (p i * Real.log (q j)) =
      ∑ i, ∑ j, p i * Real.log (q j) * Complex.normSq (W i j) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hineq := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm i j))
  simp only [mul_sub, Finset.sum_sub_distrib] at hineq
  rw [e3]
  linarith

end klein3

lemma umegaki_nonneg (A : Pair) (hA : A.IsQ) : 0 ≤ umegaki A := by
  unfold umegaki
  apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  obtain ⟨⟨⟨hρ, hρt⟩, ⟨hσ, hσt⟩⟩, hsupp⟩ := hA
  have := klein hρ hσ hρt hσt hsupp
  linarith

lemma toPair_IsQ (X : CPair) (hX : X.IsFin) : X.toPair.IsQ := by
  obtain ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩, hsupp⟩ := hX
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · show (diagonal (fun i => (X.p i : ℂ))).PosSemidef
    rw [posSemidef_diagonal_iff]
    intro i; exact_mod_cast hp0 i
  · show (diagonal (fun i => (X.p i : ℂ))).trace = 1
    rw [trace_diagonal]; exact_mod_cast hp1
  · show (diagonal (fun i => (X.q i : ℂ))).PosSemidef
    rw [posSemidef_diagonal_iff]
    intro i; exact_mod_cast hq0 i
  · show (diagonal (fun i => (X.q i : ℂ))).trace = 1
    rw [trace_diagonal]; exact_mod_cast hq1
  · show LinearMap.range (diagonal (fun i => (X.p i : ℂ))).mulVecLin ≤
      LinearMap.range (diagonal (fun i => (X.q i : ℂ))).mulVecLin
    rintro w ⟨u, rfl⟩
    refine ⟨fun i => if X.q i = 0 then 0 else (X.p i / X.q i : ℂ) * u i, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, mulVec_diagonal]
    by_cases hqi : X.q i = 0
    · simp [hqi, hsupp i hqi]
    · rw [if_neg hqi]
      have : (X.q i : ℂ) ≠ 0 := by exact_mod_cast hqi
      field_simp

lemma binary_IsFin (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : (CPair.binary t).IsFin := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [CPair.binary]
  · show ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 1
    simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [CPair.binary] <;> linarith
  · show ∑ i : Fin 2, (![t, 1 - t] : Fin 2 → ℝ) i = 1
    simp [Fin.sum_univ_two]
  · intro i hi; fin_cases i
    · simp [CPair.binary] at hi; linarith
    · simp [CPair.binary]


section conj
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma cfc_conj_diag (U : unitary (Matrix ι ι ℂ)) (v : ι → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix ι ι ℂ) * diagonal (fun j => (v j : ℂ)) * star (U : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * diagonal (fun j => ((f (v j) : ℝ) : ℂ)) *
        star (U : Matrix ι ι ℂ) := by
  have hD : IsSelfAdjoint (diagonal (fun j => (v j : ℂ))) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext j; simp
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U) :=
    LinearMap.continuous_of_finiteDimensional
      (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U).toAlgEquiv.toLinearEquiv.toLinearMap
  have hφa : IsSelfAdjoint (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
      (diagonal (fun j => (v j : ℂ)))) := by
    rw [Unitary.conjStarAlgAut_apply]
    exact IsSelfAdjoint.conjugate hD (U : Matrix ι ι ℂ)
  have h := StarAlgHomClass.map_cfc (S := ℂ) (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U) f
    (diagonal (fun j => (v j : ℂ))) (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)
    hcont hD hφa
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, cfc_diag] at h
  exact h.symm

end conj

section additivity
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma umegaki_formula (ρ σ : Matrix ι ι ℂ) (U V : unitary (Matrix ι ι ℂ)) (p q : ι → ℝ)
    (eρ : ρ = (U : Matrix ι ι ℂ) * diagonal (fun i => (p i : ℂ)) * star (U : Matrix ι ι ℂ))
    (eσ : σ = (V : Matrix ι ι ℂ) * diagonal (fun i => (q i : ℂ)) * star (V : Matrix ι ι ℂ)) :
    (ρ * cfc Real.log ρ).trace.re - (ρ * cfc Real.log σ).trace.re =
      ∑ i, p i * Real.log (p i) - ∑ i, ∑ j, p i * Real.log (q j) *
        Complex.normSq ((star (U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) i j) := by
  subst eρ eσ
  rw [cfc_conj_diag, cfc_conj_diag, trace_conj_self _ (unit_star_mul U), trace_conj_conj]
  simp only [Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]

lemma supp_col_zero {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hsupp : SuppLE ρ σ) (U V : Matrix ι ι ℂ) (p q : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (eρ : ρ = U * diagonal (fun i => (p i : ℂ)) * star U)
    (eσ : σ = V * diagonal (fun i => (q i : ℂ)) * star V) (hVu : star V * V = 1)
    (j : ι) (hqj : q j = 0) : ∀ i, p i * Complex.normSq ((star U * V) i j) = 0 := by
  have hv : σ *ᵥ (fun k => V k j) = 0 := by
    have h1 : σ * V = V * diagonal (fun i => (q i : ℂ)) := by
      rw [eσ]
      calc V * diagonal (fun i => (q i : ℂ)) * star V * V
          = V * diagonal (fun i => (q i : ℂ)) * (star V * V) := by simp only [mul_assoc]
        _ = _ := by rw [hVu, mul_one]
    funext k
    have h2 := congrFun (congrFun h1 k) j
    rw [mul_diagonal, hqj, mul_apply] at h2
    simp only [Complex.ofReal_zero, mul_zero] at h2
    simpa [mulVec, dotProduct] using h2
  have hq := supp_quad_zero hρ hσ hsupp _ hv
  have e2 : star V * ρ * V = star (star U * V) * diagonal (fun i => (p i : ℂ)) * (star U * V) := by
    rw [star_mul, star_star, eρ]; simp only [mul_assoc]
  have e3 : star (fun k => V k j) ⬝ᵥ (ρ *ᵥ (fun k => V k j)) = (star V * ρ * V) j j := by
    simp only [dotProduct, mulVec, mul_apply, star_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have e4 : (star (star U * V) * diagonal (fun i => (p i : ℂ)) * (star U * V)) j j =
      ∑ i, ((p i * Complex.normSq ((star U * V) i j) : ℝ) : ℂ) := by
    rw [mul_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_diagonal, star_apply, RCLike.star_def]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [e3, e2, e4] at hq
  have hq' : ∑ i, p i * Complex.normSq ((star U * V) i j) = 0 := by exact_mod_cast hq
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp0 i)
    (Complex.normSq_nonneg _))).mp hq' i (Finset.mem_univ _)

end additivity

section additivity2

lemma sum_identity {ι κ : Type} [Fintype ι] [Fintype κ] (p q : ι → ℝ) (p' q' : κ → ℝ)
    (M : ι → ι → ℝ) (M' : κ → κ → ℝ)
    (hp1 : ∑ i, p i = 1) (hp1' : ∑ k, p' k = 1)
    (hrow : ∀ i, ∑ j, M i j = 1) (hrow' : ∀ k, ∑ l, M' k l = 1)
    (hsup : ∀ j, q j = 0 → ∀ i, p i * M i j = 0)
    (hsup' : ∀ l, q' l = 0 → ∀ k, p' k * M' k l = 0) :
    (∑ x : ι × κ, (p x.1 * p' x.2) * Real.log (p x.1 * p' x.2) -
      ∑ x : ι × κ, ∑ y : ι × κ, (p x.1 * p' x.2) * Real.log (q y.1 * q' y.2) *
        (M x.1 y.1 * M' x.2 y.2)) =
    (∑ i, p i * Real.log (p i) - ∑ i, ∑ j, p i * Real.log (q j) * M i j) +
    (∑ k, p' k * Real.log (p' k) - ∑ k, ∑ l, p' k * Real.log (q' l) * M' k l) := by
  have t1 : ∀ i k, (p i * p' k) * Real.log (p i * p' k) =
      p i * Real.log (p i) * p' k + p i * (p' k * Real.log (p' k)) := by
    intro i k
    by_cases h1 : p i = 0
    · simp [h1]
    by_cases h2 : p' k = 0
    · simp [h2]
    rw [Real.log_mul h1 h2]; ring
  have t2 : ∀ i k j l, (p i * p' k) * Real.log (q j * q' l) * (M i j * M' k l) =
      p i * Real.log (q j) * M i j * (p' k * M' k l) +
        p i * M i j * (p' k * Real.log (q' l) * M' k l) := by
    intro i k j l
    by_cases h1 : q j = 0
    · have h := hsup j h1 i
      have e1 : (p i * p' k) * Real.log (q j * q' l) * (M i j * M' k l) =
          (p i * M i j) * (p' k * Real.log (q j * q' l) * M' k l) := by ring
      have e2 : p i * M i j * (p' k * Real.log (q' l) * M' k l) =
          (p i * M i j) * (p' k * Real.log (q' l) * M' k l) := by ring
      rw [e1, e2, h, h1]; simp
    by_cases h2 : q' l = 0
    · have h := hsup' l h2 k
      have e1 : (p i * p' k) * Real.log (q j * q' l) * (M i j * M' k l) =
          (p' k * M' k l) * (p i * Real.log (q j * q' l) * M i j) := by ring
      have e2 : p i * Real.log (q j) * M i j * (p' k * M' k l) =
          (p' k * M' k l) * (p i * Real.log (q j) * M i j) := by ring
      rw [e1, e2, h, h2]; simp
    rw [Real.log_mul h1 h2]; ring
  have hB : ∑ k, ∑ l, p' k * M' k l = 1 := by
    rw [← hp1']; refine Finset.sum_congr rfl (fun k _ => ?_); rw [← Finset.mul_sum, hrow' k, mul_one]
  have hC : ∑ i, ∑ j, p i * M i j = 1 := by
    rw [← hp1]; refine Finset.sum_congr rfl (fun i _ => ?_); rw [← Finset.mul_sum, hrow i, mul_one]
  have s1 : ∑ x : ι × κ, (p x.1 * p' x.2) * Real.log (p x.1 * p' x.2) =
      ∑ i, p i * Real.log (p i) + ∑ k, p' k * Real.log (p' k) := by
    rw [Fintype.sum_prod_type]
    simp only [t1, Finset.sum_add_distrib, ← Finset.mul_sum, hp1', mul_one]
    rw [← Finset.sum_mul, hp1, one_mul]
  have s2 : ∑ x : ι × κ, ∑ y : ι × κ, (p x.1 * p' x.2) * Real.log (q y.1 * q' y.2) *
        (M x.1 y.1 * M' x.2 y.2) =
      ∑ i, ∑ j, p i * Real.log (q j) * M i j + ∑ k, ∑ l, p' k * Real.log (q' l) * M' k l := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, t2, Finset.sum_add_distrib]
    have a1 : ∑ i, ∑ k, ∑ j, ∑ l, p i * Real.log (q j) * M i j * (p' k * M' k l) =
        ∑ i, ∑ j, p i * Real.log (q j) * M i j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [← Finset.mul_sum, hrow', mul_one, hp1']
    have a2 : ∑ i, ∑ k, ∑ j, ∑ l, p i * M i j * (p' k * Real.log (q' l) * M' k l) =
        ∑ k, ∑ l, p' k * Real.log (q' l) * M' k l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hrow, mul_one, hp1, one_mul]
    rw [a1, a2]
  rw [s1, s2]; ring

end additivity2

section additivity3

lemma exists_decomp {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hρt : ρ.trace = 1) :
    ∃ (U : unitary (Matrix ι ι ℂ)) (p : ι → ℝ),
      ρ = (U : Matrix ι ι ℂ) * diagonal (fun i => (p i : ℂ)) * star (U : Matrix ι ι ℂ) ∧
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  refine ⟨hρ.1.eigenvectorUnitary, hρ.1.eigenvalues, herm_conj_eq hρ.1, hρ.eigenvalues_nonneg, ?_⟩
  have h := hρ.1.trace_eq_sum_eigenvalues
  rw [hρt] at h
  have h2 : ((∑ i, hρ.1.eigenvalues i : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
  exact_mod_cast h2

lemma kron_unitary_mem {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : unitary (Matrix ι ι ℂ)) (U' : unitary (Matrix κ κ ℂ)) :
    kroneckerMap (· * ·) (U : Matrix ι ι ℂ) (U' : Matrix κ κ ℂ) ∈
      unitary (Matrix (ι × κ) (ι × κ) ℂ) :=
  Matrix.kronecker_mem_unitary U.2 U'.2

lemma kron_decomp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : unitary (Matrix ι ι ℂ)) (U' : unitary (Matrix κ κ ℂ)) (p : ι → ℝ) (p' : κ → ℝ) :
    kroneckerMap (· * ·)
      ((U : Matrix ι ι ℂ) * diagonal (fun i => (p i : ℂ)) * star (U : Matrix ι ι ℂ))
      ((U' : Matrix κ κ ℂ) * diagonal (fun i => (p' i : ℂ)) * star (U' : Matrix κ κ ℂ)) =
    kroneckerMap (· * ·) (U : Matrix ι ι ℂ) (U' : Matrix κ κ ℂ) *
      diagonal (fun x : ι × κ => ((p x.1 * p' x.2 : ℝ) : ℂ)) *
      star (kroneckerMap (· * ·) (U : Matrix ι ι ℂ) (U' : Matrix κ κ ℂ)) := by
  change ((U : Matrix ι ι ℂ) * diagonal (fun i => (p i : ℂ)) * star (U : Matrix ι ι ℂ)) ⊗ₖ
      ((U' : Matrix κ κ ℂ) * diagonal (fun i => (p' i : ℂ)) * star (U' : Matrix κ κ ℂ)) =
    ((U : Matrix ι ι ℂ) ⊗ₖ (U' : Matrix κ κ ℂ)) *
      diagonal (fun x : ι × κ => ((p x.1 * p' x.2 : ℝ) : ℂ)) *
      star ((U : Matrix ι ι ℂ) ⊗ₖ (U' : Matrix κ κ ℂ))
  rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
    star_eq_conjTranspose, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker]
  congr 2
  funext x; push_cast; rfl

theorem umegaki_add (A B : Pair) (hA : A.IsQ) (hB : B.IsQ) :
    umegaki (A.tensor B) = umegaki A + umegaki B := by
  obtain ⟨⟨⟨hρ, hρt⟩, ⟨hσ, hσt⟩⟩, hsupp⟩ := hA
  obtain ⟨⟨⟨hτ, hτt⟩, ⟨hω, hωt⟩⟩, hsupp'⟩ := hB
  obtain ⟨U, p, eρ, hp0, hp1⟩ := exists_decomp hρ hρt
  obtain ⟨V, q, eσ, hq0, hq1⟩ := exists_decomp hσ hσt
  obtain ⟨U', p', eτ, hp0', hp1'⟩ := exists_decomp hτ hτt
  obtain ⟨V', q', eω, hq0', hq1'⟩ := exists_decomp hω hωt
  have hsup := supp_col_zero hρ.1 hσ.1 hsupp U V p q hp0 eρ eσ (unit_star_mul V)
  have hsup' := supp_col_zero hτ.1 hω.1 hsupp' U' V' p' q' hp0' eτ eω (unit_star_mul V')
  have hWW : (star (U : Matrix A.ι A.ι ℂ) * V) * star (star (U : Matrix A.ι A.ι ℂ) * V) = 1 := by
    rw [star_mul, star_star]
    calc star (U : Matrix A.ι A.ι ℂ) * V * (star (V : Matrix A.ι A.ι ℂ) * U)
        = star (U : Matrix A.ι A.ι ℂ) * ((V : Matrix A.ι A.ι ℂ) * star (V : Matrix A.ι A.ι ℂ)) * U := by
          simp only [mul_assoc]
      _ = 1 := by rw [unit_mul_star V, mul_one, unit_star_mul U]
  have hWW' : (star (U' : Matrix B.ι B.ι ℂ) * V') * star (star (U' : Matrix B.ι B.ι ℂ) * V') = 1 := by
    rw [star_mul, star_star]
    calc star (U' : Matrix B.ι B.ι ℂ) * V' * (star (V' : Matrix B.ι B.ι ℂ) * U')
        = star (U' : Matrix B.ι B.ι ℂ) * ((V' : Matrix B.ι B.ι ℂ) * star (V' : Matrix B.ι B.ι ℂ)) * U' := by
          simp only [mul_assoc]
      _ = 1 := by rw [unit_mul_star V', mul_one, unit_star_mul U']
  have hrow := unit_row_sum _ hWW
  have hrow' := unit_row_sum _ hWW'
  let UU : unitary (Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ) := ⟨_, kron_unitary_mem U U'⟩
  let VV : unitary (Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ) := ⟨_, kron_unitary_mem V V'⟩
  have eρρ : kroneckerMap (· * ·) A.ρ B.ρ = (UU : Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ) *
      diagonal (fun x : A.ι × B.ι => ((p x.1 * p' x.2 : ℝ) : ℂ)) * star (UU : Matrix _ _ ℂ) := by
    rw [eρ, eτ, kron_decomp]
  have eσσ : kroneckerMap (· * ·) A.σ B.σ = (VV : Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ) *
      diagonal (fun x : A.ι × B.ι => ((q x.1 * q' x.2 : ℝ) : ℂ)) * star (VV : Matrix _ _ ℂ) := by
    rw [eσ, eω, kron_decomp]
  have hWkron : ∀ x y : A.ι × B.ι,
      Complex.normSq ((star (UU : Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ) *
        (VV : Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ)) x y) =
        Complex.normSq ((star (U : Matrix A.ι A.ι ℂ) * (V : Matrix A.ι A.ι ℂ)) x.1 y.1) *
          Complex.normSq ((star (U' : Matrix B.ι B.ι ℂ) * (V' : Matrix B.ι B.ι ℂ)) x.2 y.2) := by
    intro x y
    have : star (UU : Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ) * (VV : Matrix (A.ι × B.ι) (A.ι × B.ι) ℂ) =
        (star (U : Matrix A.ι A.ι ℂ) * (V : Matrix A.ι A.ι ℂ)) ⊗ₖ
          (star (U' : Matrix B.ι B.ι ℂ) * (V' : Matrix B.ι B.ι ℂ)) := by
      show star ((U : Matrix A.ι A.ι ℂ) ⊗ₖ (U' : Matrix B.ι B.ι ℂ)) *
        ((V : Matrix A.ι A.ι ℂ) ⊗ₖ (V' : Matrix B.ι B.ι ℂ)) = _
      rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]
      rfl
    rw [this, kronecker_apply, Complex.normSq_mul]
  unfold umegaki
  show ((kroneckerMap (· * ·) A.ρ B.ρ * cfc Real.log (kroneckerMap (· * ·) A.ρ B.ρ)).trace.re -
      (kroneckerMap (· * ·) A.ρ B.ρ * cfc Real.log (kroneckerMap (· * ·) A.σ B.σ)).trace.re) /
        Real.log 2 =
      ((A.ρ * cfc Real.log A.ρ).trace.re - (A.ρ * cfc Real.log A.σ).trace.re) / Real.log 2 +
      ((B.ρ * cfc Real.log B.ρ).trace.re - (B.ρ * cfc Real.log B.σ).trace.re) / Real.log 2
  rw [← add_div]
  congr 1
  rw [umegaki_formula _ _ UU VV _ _ eρρ eσσ, umegaki_formula _ _ U V p q eρ eσ,
    umegaki_formula _ _ U' V' p' q' eτ eω]
  have key := sum_identity p q p' q' (fun i j => Complex.normSq
    ((star (U : Matrix A.ι A.ι ℂ) * (V : Matrix A.ι A.ι ℂ)) i j)) (fun k l => Complex.normSq
    ((star (U' : Matrix B.ι B.ι ℂ) * (V' : Matrix B.ι B.ι ℂ)) k l)) hp1 hp1' hrow hrow' hsup hsup'
  refine Eq.trans ?_ key
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [hWkron x y]

end additivity3

section cor9

lemma trace_submatrix_equiv' {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ κ ℂ) (e : ι ≃ κ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp e (fun k => M k k)

lemma range_le_factor {ι : Type} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (h : SuppLE ρ σ) : ∃ X : Matrix ι ι ℂ, ρ = σ * X := by
  have hc : ∀ j, ∃ x : ι → ℂ, σ *ᵥ x = ρ *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (h (LinearMap.mem_range.mpr ⟨Pi.single j 1, rfl⟩))
    exact ⟨x, hx⟩
  choose x hx using hc
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  ext i j
  have := congrFun (hx j) i
  simp only [mulVec_single_one, Matrix.col_apply] at this
  rw [← this]
  simp [mul_apply, mulVec, dotProduct]

lemma one_sub_submatrix {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (Λ : Matrix β β ℂ) : 1 - Λ.submatrix e e = (1 - Λ).submatrix e e := by
  ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

lemma submatrix_mul_aux {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (M : Matrix β β ℂ)
    (N : Matrix α α ℂ) : M.submatrix e e * N = (M * N.submatrix e.symm e.symm).submatrix e e := by
  ext i j
  simp only [mul_apply, submatrix_apply]
  rw [← Equiv.sum_comp e]
  simp [Equiv.symm_apply_apply]

lemma tensor_IsQ (A C : Pair) (hA : A.IsQ) (hC : C.IsQ) : (A.tensor C).IsQ := by
  obtain ⟨⟨⟨hρ, hρt⟩, ⟨hσ, hσt⟩⟩, hsupp⟩ := hA
  obtain ⟨⟨⟨hτ, hτt⟩, ⟨hω, hωt⟩⟩, hsupp'⟩ := hC
  refine ⟨⟨⟨hρ.kronecker hτ, ?_⟩, ⟨hσ.kronecker hω, ?_⟩⟩, ?_⟩
  · show (A.ρ ⊗ₖ C.ρ).trace = 1
    rw [trace_kronecker, hρt, hτt, one_mul]
  · show (A.σ ⊗ₖ C.σ).trace = 1
    rw [trace_kronecker, hσt, hωt, one_mul]
  · show LinearMap.range (A.ρ ⊗ₖ C.ρ).mulVecLin ≤ LinearMap.range (A.σ ⊗ₖ C.σ).mulVecLin
    obtain ⟨X, hX⟩ := range_le_factor hsupp
    obtain ⟨Y, hY⟩ := range_le_factor hsupp'
    rintro w ⟨u, rfl⟩
    refine ⟨(X ⊗ₖ Y) *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [hX, hY, mul_kronecker_mul, mulVec_mulVec]

lemma pguess_reindex (A B : Pair) (e : A.ι ≃ B.ι)
    (hρ : B.ρ = A.ρ.submatrix e.symm e.symm) (hσ : B.σ = A.σ.submatrix e.symm e.symm) (t : ℝ) :
    B.pguess t = A.pguess t := by
  unfold Pair.pguess
  congr 1
  ext v
  constructor
  · rintro ⟨Λ, hΛ, rfl⟩
    refine ⟨Λ.submatrix e e, ⟨hΛ.1.submatrix e, ?_⟩, ?_⟩
    · rw [one_sub_submatrix]; exact hΛ.2.submatrix e
    · rw [hρ, hσ, one_sub_submatrix, submatrix_mul_aux, submatrix_mul_aux,
        trace_submatrix_equiv', trace_submatrix_equiv']
  · rintro ⟨Λ, hΛ, rfl⟩
    refine ⟨Λ.submatrix e.symm e.symm, ⟨hΛ.1.submatrix e.symm, ?_⟩, ?_⟩
    · rw [one_sub_submatrix]; exact hΛ.2.submatrix e.symm
    · rw [hρ, hσ, one_sub_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        trace_submatrix_equiv', trace_submatrix_equiv']

lemma restr_tensor_eq (D : Pair → ℝ) (hQLD : IsQLD D) (X Y : CPair) (hX : X.IsFin)
    (hY : Y.IsFin) : D (X.tensor Y).toPair = D (X.toPair.tensor Y.toPair) := by
  have hXY : (X.toPair.tensor Y.toPair).IsQ := tensor_IsQ _ _ (toPair_IsQ X hX) (toPair_IsQ Y hY)
  have hXY' : (X.tensor Y).toPair.IsQ := by
    apply toPair_IsQ
    obtain ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩, hs⟩ := hX
    obtain ⟨⟨hp0', hp1'⟩, ⟨hq0', hq1'⟩, hs'⟩ := hY
    refine ⟨⟨fun i => mul_nonneg (hp0 _) (hp0' _), ?_⟩, ⟨fun i => mul_nonneg (hq0 _) (hq0' _), ?_⟩, ?_⟩
    · show ∑ i : Fin (X.n * Y.n), X.p (finProdFinEquiv.symm i).1 * Y.p (finProdFinEquiv.symm i).2 = 1
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun x => X.p x.1 * Y.p x.2), Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hp1', mul_one, hp1]
    · show ∑ i : Fin (X.n * Y.n), X.q (finProdFinEquiv.symm i).1 * Y.q (finProdFinEquiv.symm i).2 = 1
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun x => X.q x.1 * Y.q x.2), Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hq1', mul_one, hq1]
    · intro i hi
      show X.p (finProdFinEquiv.symm i).1 * Y.p (finProdFinEquiv.symm i).2 = 0
      rcases mul_eq_zero.mp hi with h | h
      · rw [hs _ h, zero_mul]
      · rw [hs' _ h, mul_zero]
  have hρ : (X.tensor Y).toPair.ρ =
      (X.toPair.tensor Y.toPair).ρ.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    show (diagonal (fun i : Fin (X.n * Y.n) => (((X.tensor Y).p i : ℝ) : ℂ))) =
      (diagonal (fun i => (X.p i : ℂ)) ⊗ₖ diagonal (fun i => (Y.p i : ℂ))).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm
    ext a b
    rw [submatrix_apply, diagonal_kronecker_diagonal, diagonal_apply, diagonal_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, CPair.tensor]
    split_ifs <;> push_cast <;> rfl
  have hσ : (X.tensor Y).toPair.σ =
      (X.toPair.tensor Y.toPair).σ.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    show (diagonal (fun i : Fin (X.n * Y.n) => (((X.tensor Y).q i : ℝ) : ℂ))) =
      (diagonal (fun i => (X.q i : ℂ)) ⊗ₖ diagonal (fun i => (Y.q i : ℂ))).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm
    ext a b
    rw [submatrix_apply, diagonal_kronecker_diagonal, diagonal_apply, diagonal_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, CPair.tensor]
    split_ifs <;> push_cast <;> rfl
  have hpg : ∀ t, (X.tensor Y).toPair.pguess t = (X.toPair.tensor Y.toPair).pguess t :=
    pguess_reindex (X.toPair.tensor Y.toPair) (X.tensor Y).toPair finProdFinEquiv hρ hσ
  apply le_antisymm
  · exact hQLD _ _ hXY hXY' (fun t _ => (hpg t).le)
  · exact hQLD _ _ hXY' hXY (fun t _ => (hpg t).ge)

end cor9

end T7

open T7

theorem solution :
    (IsQLD umegaki ∧ LorenzCont (restr umegaki) ∧ IsAdditive umegaki ∧
      umegaki (CPair.binary (1 / 2)).toPair = 1) ∧
    ∀ D : Pair → ℝ, IsQLD D → LorenzCont (restr D) → IsAdditive D →
      D (CPair.binary (1 / 2)).toPair = 1 → ∀ A : Pair, A.IsQ → D A = umegaki A := by
  have hu := (CatalyticLorenzRE.eq_31).2 id continuousOn_id monotoneOn_id
  have hcatU : IsCatMono umegaki := hu.1
  have hQLDU : IsQLD umegaki := (CatalyticLorenzRE.eq_25.2.2 umegaki hcatU).1
  refine ⟨⟨hQLDU, hu.2, fun A B hA hB => umegaki_add A B hA hB, ?_⟩, ?_⟩
  · rw [umegaki_binary, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two, neg_neg]
  · intro D hQLD hcont hadd hbit A hA
    have hmono : ClassLorenzMono (restr D) := fun X Y hX hY hXY =>
      hQLD X.toPair Y.toPair (toPair_IsQ X hX) (toPair_IsQ Y hY) hXY
    have haddcl : IsAdditiveCl (restr D) := fun X Y hX hY => by
      show D (X.tensor Y).toPair = D X.toPair + D Y.toPair
      rw [restr_tensor_eq D hQLD X Y hX hY]
      exact hadd _ _ (toPair_IsQ X hX) (toPair_IsQ Y hY)
    obtain ⟨h1, hexp⟩ := CatalyticLorenzRE.lemma_15 (restr D) hmono haddcl hbit
    have hcat : IsCatMono D := by
      rintro A B hA hB ⟨C, hC, hAC⟩
      have h := hQLD _ _ (tensor_IsQ A C hA hC) (tensor_IsQ B C hB hC) hAC
      rw [hadd A C hA hC, hadd B C hB hC] at h
      linarith
    exact CatalyticLorenzRE.theorem_7 D h1 hcont hexp hcat A hA
