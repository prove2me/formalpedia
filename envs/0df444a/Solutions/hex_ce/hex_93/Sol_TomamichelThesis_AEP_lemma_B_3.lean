-- Prove2me | solution 1 for TomamichelThesis.AEP.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:16:25.212015+00:00
-- url     : https://prove2.me/submissions/209de350-0bd6-4edb-ae53-0abfaada71a2

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology
open TomamichelThesis.AEP

noncomputable section

namespace B3

def conjAlg {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1) :
    Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ where
  toFun M := U * M * Uᴴ
  map_one' := by simp [hR]
  map_mul' a b := by
    have h2 : U * a * Uᴴ * (U * b * Uᴴ) = U * a * (Uᴴ * U) * b * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [h2, hL]; simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, hR]

lemma spec_sub {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1)
    (s : ι → ℝ) (x : ℝ)
    (hx : x ∈ spectrum ℝ (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ)) : ∃ i, s i = x := by
  by_contra hne
  push Not at hne
  refine hx ?_
  show IsUnit (algebraMap ℝ (Matrix ι ι ℂ) x - _)
  have hUu : IsUnit U := ⟨⟨U, Uᴴ, hR, hL⟩, rfl⟩
  have hUu' : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hL, hR⟩, rfl⟩
  have : algebraMap ℝ (Matrix ι ι ℂ) x - U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i => ((x : ℂ) - (s i : ℂ))) * Uᴴ := by
    have h1 : algebraMap ℝ (Matrix ι ι ℂ) x = U * Matrix.diagonal (fun _ => (x : ℂ)) * Uᴴ := by
      have : Matrix.diagonal (fun _ : ι => (x : ℂ)) = algebraMap ℝ (Matrix ι ι ℂ) x := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Matrix.diagonal_apply, hij, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      rw [this, Algebra.algebraMap_eq_smul_one]; simp [hR]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [this]
  refine (hUu.mul ?_).mul hUu'
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  refine IsUnit.mk0 _ ?_
  intro h0
  apply hne i
  have : (x : ℂ) = (s i : ℂ) := sub_eq_zero.mp h0
  exact_mod_cast this.symm

lemma cfc_conj {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1)
    (s : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (s i) : ℂ)) * Uᴴ := by
  set A := U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ with hA
  have hAh : IsSelfAdjoint A := by
    show star A = A
    have : (Matrix.diagonal (fun i => (s i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
    simp [hA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, this]
  classical
  let S : Finset ℝ := Finset.univ.image s
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ i, p.eval (s i) = f (s i) := by
    intro i
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) f Function.injective_id.injOn
      (Finset.mem_image_of_mem s (Finset.mem_univ i))
    simpa [p] using this
  have h1 : cfc f A = cfc (fun x => p.eval x) A := by
    apply cfc_congr
    intro x hx
    obtain ⟨i, hi⟩ := spec_sub U hL hR s x hx
    subst hi; exact (hp i).symm
  rw [h1, cfc_polynomial p A hAh]
  have h2 : A = conjAlg U hL hR ((Matrix.diagonalAlgHom ℝ : (ι → ℂ) →ₐ[ℝ] Matrix ι ι ℂ) (fun i => (s i : ℂ))) := by
    simp [conjAlg, hA]
  rw [h2, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
  have h3 : ∀ j, Polynomial.aeval ((s j : ℝ) : ℂ) p = ((f (s j) : ℝ) : ℂ) := fun j => by
    rw [← hp j]; exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (s j) p
  simp [conjAlg, h3]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma spec_dec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℂ) (μ : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ ∧ (∀ i, μ i = hA.eigenvalues i) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ), hA.eigenvalues, ?_, ?_, ?_, fun _ => rfl⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl

lemma spec_dec_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ (U : Matrix ι ι ℂ) (μ : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ ∧ (∀ i, 0 ≤ μ i) := by
  obtain ⟨U, μ, h1, h2, h3, h4⟩ := spec_dec hA.isHermitian
  exact ⟨U, μ, h1, h2, h3, fun i => by rw [h4]; exact hA.eigenvalues_nonneg i⟩

end B3

namespace B3c
variable {K : Type} [Fintype K]

def Z (c t : K → ℝ) (s : ℝ) : ℝ := ∑ k, c k * Real.exp (s * t k)
def hfun (c t : K → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then ∑ k, c k * t k else Real.log (Z c t s) / s

lemma Z_pos {c t : K → ℝ} (hc : ∀ k, 0 ≤ c k) (h1 : ∑ k, c k = 1) (s : ℝ) : 0 < Z c t s := by
  unfold Z
  by_contra h; push Not at h
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ c k * Real.exp (s * t k) :=
    fun k _ => mul_nonneg (hc k) (Real.exp_pos _).le
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h (Finset.sum_nonneg hnn))
  have : ∑ k, c k = 0 := Finset.sum_eq_zero fun k hk => by
    rcases mul_eq_zero.mp (h0 k hk) with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  linarith

lemma jensen {c t : K → ℝ} (hc : ∀ k, 0 ≤ c k) (h1 : ∑ k, c k = 1) (s : ℝ) :
    s * ∑ k, c k * t k ≤ Real.log (Z c t s) := by
  rw [Real.le_log_iff_exp_le (Z_pos hc h1 s)]
  have hZ : Z c t s = Real.exp (s * ∑ k, c k * t k) *
      ∑ k, c k * Real.exp (s * (t k - ∑ k, c k * t k)) := by
    unfold Z; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hZ]
  have h2 : 1 ≤ ∑ k, c k * Real.exp (s * (t k - ∑ k, c k * t k)) := by
    have e : ∀ k, c k * (s * (t k - ∑ k, c k * t k) + 1) =
        s * (c k * t k) - s * (∑ k, c k * t k) * c k + c k := by intro k; ring
    calc (1 : ℝ) = ∑ k, c k * (s * (t k - ∑ k, c k * t k) + 1) := by
          simp_rw [e]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
          ring
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hc k)
  nlinarith [Real.exp_pos (s * ∑ k, c k * t k)]

lemma pm {c t : K → ℝ} (hc : ∀ k, 0 ≤ c k) (h1 : ∑ k, c k = 1) (s s' : ℝ) (hs : s ≠ 0)
    (hp : 1 ≤ s' / s) : s' / s * Real.log (Z c t s) ≤ Real.log (Z c t s') := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ c (fun k => Real.exp (s * t k))
    (fun k _ => hc k) h1 (fun k _ => (Real.exp_pos _).le) hp
  have e : ∀ k, Real.exp (s * t k) ^ (s' / s) = Real.exp (s' * t k) := by
    intro k
    rw [← Real.exp_mul]; congr 1; field_simp
  simp_rw [e] at h
  rw [← Real.log_rpow (Z_pos hc h1 s)]
  exact Real.log_le_log (Real.rpow_pos_of_pos (Z_pos hc h1 s) _) h

lemma hmono {c t : K → ℝ} (hc : ∀ k, 0 ≤ c k) (h1 : ∑ k, c k = 1) {s s' : ℝ} (hss : s ≤ s') :
    hfun c t s ≤ hfun c t s' := by
  have hpos : ∀ u : ℝ, 0 < u → ∑ k, c k * t k ≤ Real.log (Z c t u) / u := by
    intro u hu
    rw [le_div_iff₀ hu]; linarith [jensen (t := t) hc h1 u]
  have hneg : ∀ u : ℝ, u < 0 → Real.log (Z c t u) / u ≤ ∑ k, c k * t k := by
    intro u hu
    rw [div_le_iff_of_neg hu]; linarith [jensen (t := t) hc h1 u]
  rcases hss.eq_or_lt with rfl | hlt
  · exact le_rfl
  unfold hfun
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [if_neg hs.ne]
    rcases lt_trichotomy s' 0 with hs' | hs' | hs'
    · rw [if_neg hs'.ne]
      have hp : 1 ≤ s / s' := by rw [le_div_iff_of_neg hs']; linarith
      have h := pm (t := t) hc h1 s' s hs'.ne hp
      have e : Real.log (Z c t s') / s' - Real.log (Z c t s) / s =
          (s / s' * Real.log (Z c t s') - Real.log (Z c t s)) / s := by
        have := hs.ne; have := hs'.ne
        field_simp
      have : 0 ≤ Real.log (Z c t s') / s' - Real.log (Z c t s) / s := by
        rw [e]; exact div_nonneg_of_nonpos (by linarith) hs.le
      linarith
    · rw [if_pos hs']; exact hneg s hs
    · rw [if_neg hs'.ne']; exact (hneg s hs).trans (hpos s' hs')
  · rw [if_pos hs, if_neg (by linarith : s' ≠ 0)]; exact hpos s' (by linarith)
  · have hs' : 0 < s' := by linarith
    rw [if_neg hs.ne', if_neg hs'.ne']
    have hp : 1 ≤ s' / s := by rw [le_div_iff₀ hs]; linarith
    have h := pm (t := t) hc h1 s s' hs.ne' hp
    have e : Real.log (Z c t s') / s' - Real.log (Z c t s) / s =
        (Real.log (Z c t s') - s' / s * Real.log (Z c t s)) / s' := by
      have := hs.ne'; have := hs'.ne'
      field_simp
    have : 0 ≤ Real.log (Z c t s') / s' - Real.log (Z c t s) / s := by
      rw [e]; exact div_nonneg (by linarith) hs'.le
    linarith

end B3c

namespace B3
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ind (x : ℝ) : ℝ := if x = 0 then (0 : ℝ) else 1

lemma suppProj_eq (A : Matrix ι ι ℂ) : suppProj A = cfc ind A := rfl

def wt (U V : Matrix ι ι ℂ) (i j : ι) : ℝ := Complex.normSq ((Uᴴ * V) i j)

lemma dsum (U V : Matrix ι ι ℂ) (x y : ι → ℝ) :
    ((U * diagonal (fun i => (x i : ℂ)) * Uᴴ) * (V * diagonal (fun i => (y i : ℂ)) * Vᴴ)).trace =
      ((∑ i, ∑ j, x i * y j * wt U V i j : ℝ) : ℂ) := by
  have h1 : (U * diagonal (fun i => (x i : ℂ)) * Uᴴ) * (V * diagonal (fun i => (y i : ℂ)) * Vᴴ) =
      U * (diagonal (fun i => (x i : ℂ)) * (Uᴴ * V) * diagonal (fun i => (y i : ℂ)) * Vᴴ) := by
    simp only [Matrix.mul_assoc]
  have h2 : (Uᴴ * V)ᴴ = Vᴴ * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc _ Vᴴ U, ← h2]
  rw [Matrix.trace]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  unfold wt
  rw [← Complex.mul_conj]
  simp only [Complex.star_def]
  ring

lemma wt_nonneg (U V : Matrix ι ι ℂ) (i j : ι) : 0 ≤ wt U V i j := Complex.normSq_nonneg _

lemma wt_row (U V : Matrix ι ι ℂ) (hUL : Uᴴ * U = 1) (hVR : V * Vᴴ = 1) (i : ι) :
    ∑ j, wt U V i j = 1 := by
  have h : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVR, Matrix.mul_one, hUL]
  have h2 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : ((∑ j, wt U V i j : ℝ) : ℂ) = 1 := by
    rw [← h2]; push_cast
    apply Finset.sum_congr rfl; intro j _
    unfold wt
    rw [← Complex.mul_conj, Matrix.conjTranspose_apply]; rfl
  exact_mod_cast h3

lemma trace_conj (U D : Matrix ι ι ℂ) (hL : Uᴴ * U = 1) : (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hL, Matrix.one_mul]

lemma supp_cl (U V : Matrix ι ι ℂ) (a b : ι → ℝ) (hUL : Uᴴ * U = 1) (hVL : Vᴴ * V = 1)
    (h : SuppLE (U * diagonal (fun i => (a i : ℂ)) * Uᴴ) (V * diagonal (fun i => (b i : ℂ)) * Vᴴ))
    (i j : ι) (hb : b j = 0) (hw : wt U V i j ≠ 0) : a i = 0 := by
  have h1 : (V * diagonal (fun i => (b i : ℂ)) * Vᴴ) * V = V * diagonal (fun i => (b i : ℂ)) := by
    rw [Matrix.mul_assoc, hVL, Matrix.mul_one]
  have hv : (V * diagonal (fun i => (b i : ℂ)) * Vᴴ) *ᵥ (fun k => V k j) = 0 := by
    funext k
    have := congrFun (congrFun h1 k) j
    rw [Matrix.mul_diagonal, hb] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h2 := h _ hv
  have h3 : ((U * diagonal (fun i => (a i : ℂ)) * Uᴴ) * V) = U * (diagonal (fun i => (a i : ℂ)) * (Uᴴ * V)) := by
    simp only [Matrix.mul_assoc]
  have h4 : ∀ k, ((U * diagonal (fun i => (a i : ℂ)) * Uᴴ) * V) k j = 0 := by
    intro k
    have := congrFun h2 k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h5 : (Uᴴ * ((U * diagonal (fun i => (a i : ℂ)) * Uᴴ) * V)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro k _; rw [h4 k, mul_zero]
  rw [h3, ← Matrix.mul_assoc, hUL, Matrix.one_mul, Matrix.diagonal_mul] at h5
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact_mod_cast h6
  · exfalso; apply hw; unfold wt; rw [h6]; simp

lemma term_pow (a b w α : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : α ≠ 0)
    (hs : b = 0 → w ≠ 0 → a = 0) :
    a ^ α * b ^ (1 - α) * w = a * w * Real.exp ((α - 1) * (Real.log a - Real.log b)) := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases ha0 : a = 0
  · simp [ha0, Real.zero_rpow hα]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (fun h => ha0 (hs h.symm hw))
  rw [Real.rpow_def_of_pos hap, Real.rpow_def_of_pos hbp]
  have key : a * Real.exp ((α - 1) * (Real.log a - Real.log b)) =
      Real.exp (Real.log a * α) * Real.exp (Real.log b * (1 - α)) := by
    calc a * Real.exp ((α - 1) * (Real.log a - Real.log b))
        = Real.exp (Real.log a) * Real.exp ((α - 1) * (Real.log a - Real.log b)) := by
          rw [Real.exp_log hap]
      _ = Real.exp (Real.log a + (α - 1) * (Real.log a - Real.log b)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log a * α + Real.log b * (1 - α)) := by congr 1; ring
      _ = _ := Real.exp_add _ _
  rw [← key]; ring

lemma term_zero (a b w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : b = 0 → w ≠ 0 → a = 0) :
    ind a * b * w = a * w * Real.exp ((0 - 1) * (Real.log a - Real.log b)) := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases ha0 : a = 0
  · simp [ha0, ind]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (fun h => ha0 (hs h.symm hw))
  have key : a * Real.exp ((0 - 1) * (Real.log a - Real.log b)) = b := by
    calc a * Real.exp ((0 - 1) * (Real.log a - Real.log b))
        = Real.exp (Real.log a) * Real.exp ((0 - 1) * (Real.log a - Real.log b)) := by
          rw [Real.exp_log hap]
      _ = Real.exp (Real.log a + (0 - 1) * (Real.log a - Real.log b)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log b) := by congr 1; ring
      _ = b := Real.exp_log hbp
  have : ind a = 1 := by simp [ind, ha0]
  rw [this, one_mul, mul_right_comm, key]

open B3c in
lemma renyi_classical {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    ∃ c t : ι × ι → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧
      ∀ α : ℝ, 0 ≤ α → renyi α ρ σ = (((-hfun c t (α - 1) / Real.log 2 : ℝ)) : EReal) := by
  obtain ⟨U, a, hUL, hUR, hdecA, ha⟩ := spec_dec_psd hρ
  obtain ⟨V, b, hVL, hVR, hdecB, hb⟩ := spec_dec_psd hσ
  have hs : ∀ i j, b j = 0 → wt U V i j ≠ 0 → a i = 0 := by
    intro i j
    apply supp_cl U V a b hUL hVL
    rw [← hdecA, ← hdecB]; exact hsupp
  have hsum_a : ∑ i, a i = 1 := by
    have h := htr
    rw [hdecA, trace_conj U _ hUL, Matrix.trace_diagonal] at h
    exact_mod_cast h
  have hrow := wt_row U V hUL hVR
  set c : ι × ι → ℝ := fun k => a k.1 * wt U V k.1 k.2 with hc_def
  set t : ι × ι → ℝ := fun k => Real.log (a k.1) - Real.log (b k.2) with ht_def
  have hc : ∀ k, 0 ≤ c k := fun k => mul_nonneg (ha _) (wt_nonneg _ _ _ _)
  have hc1 : ∑ k, c k = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hc_def]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    exact hsum_a
  have hcf : ∀ f : ℝ → ℝ, cfc f ρ = U * diagonal (fun i => ((f (a i) : ℝ) : ℂ)) * Uᴴ := by
    intro f; conv_lhs => rw [hdecA]
    exact cfc_conj U hUL hUR a f
  have hcg : ∀ f : ℝ → ℝ, cfc f σ = V * diagonal (fun i => ((f (b i) : ℝ) : ℂ)) * Vᴴ := by
    intro f; conv_lhs => rw [hdecB]
    exact cfc_conj V hVL hVR b f
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZpos := fun s => Z_pos (t := t) hc hc1 s
  -- power traces
  have hpow : ∀ α : ℝ, α ≠ 0 →
      (cfc (fun x : ℝ => x ^ α) ρ * cfc (fun x : ℝ => x ^ (1 - α)) σ).trace.re = Z c t (α - 1) := by
    intro α hα
    rw [hcf, hcg, dsum, Complex.ofReal_re]
    unfold Z
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact term_pow (a i) (b j) (wt U V i j) α (ha i) (hb j) hα (hs i j)
  have hzero : (suppProj ρ * σ).trace.re = Z c t (0 - 1) := by
    rw [suppProj_eq, hcf]
    conv_lhs => rw [hdecB]
    rw [dsum, Complex.ofReal_re]
    unfold Z
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact term_zero (a i) (b j) (wt U V i j) (ha i) (hb j) (hs i j)
  have hlog : (ρ * (cfc (Real.logb 2) σ - cfc (Real.logb 2) ρ)).trace.re =
      -(∑ k, c k * t k) / Real.log 2 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have e1 : (ρ * cfc (Real.logb 2) σ).trace.re =
        ∑ i, ∑ j, a i * Real.logb 2 (b j) * wt U V i j := by
      rw [hcg]; conv_lhs => rw [hdecA]
      rw [dsum, Complex.ofReal_re]
    have e2 : (ρ * cfc (Real.logb 2) ρ).trace.re =
        ∑ i, ∑ j, a i * wt U V i j * Real.logb 2 (a i) := by
      rw [hcf]; conv_lhs => rw [hdecA]
      have : (U * diagonal (fun i => (a i : ℂ)) * Uᴴ) *
          (U * diagonal (fun i => ((Real.logb 2 (a i) : ℝ) : ℂ)) * Uᴴ) =
          U * (diagonal (fun i => (a i : ℂ)) * diagonal (fun i => ((Real.logb 2 (a i) : ℝ) : ℂ))) * Uᴴ := by
        calc _ = U * diagonal (fun i => (a i : ℂ)) * (Uᴴ * U) *
              diagonal (fun i => ((Real.logb 2 (a i) : ℝ) : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUL]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      rw [this, trace_conj U _ hUL, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [mul_right_comm (a i) _ (Real.logb 2 (a i))]
      rw [← Finset.mul_sum, hrow, mul_one]
    rw [e1, e2, Fintype.sum_prod_type, ← Finset.sum_sub_distrib, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [hc_def, ht_def, Real.logb]
    field_simp
    ring
  refine ⟨c, t, hc, hc1, ?_⟩
  intro α hα
  by_cases h0 : α = 0
  · subst h0
    simp only [renyi, if_true]
    rw [hzero]
    simp only [log2E, not_le.mpr (hZpos _), if_false]
    congr 1
    unfold hfun
    rw [if_neg (by norm_num)]
    unfold Real.logb
    field_simp
    ring
  by_cases h1 : α = 1
  · subst h1
    simp only [renyi, if_neg one_ne_zero, if_true]
    unfold relEnt
    rw [if_pos hsupp, hlog]
    congr 1
    unfold hfun
    rw [if_pos (by norm_num)]
  · simp only [renyi, if_neg h0, if_neg h1]
    rw [if_neg (fun h => h.2 hsupp), hpow α h0]
    simp only [log2E, not_le.mpr (hZpos _), if_false]
    rw [← EReal.coe_mul]
    congr 1
    unfold hfun
    have h1' : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h1'' : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [if_neg h1']
    unfold Real.logb
    field_simp
    ring

end B3

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (hβ : 0 ≤ β) (hβα : β ≤ α)
    (ρ σ : Matrix ι ι ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    renyi α ρ σ ≤ renyi β ρ σ := by
  obtain ⟨c, t, hc, hc1, hren⟩ := B3.renyi_classical hρ.1 hρ.2 hσ hsupp
  rw [hren α (hβ.trans hβα), hren β hβ, EReal.coe_le_coe_iff]
  have h := B3c.hmono (t := t) hc hc1 (show β - 1 ≤ α - 1 by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_le_div_of_nonneg_right (neg_le_neg h) hl2.le
