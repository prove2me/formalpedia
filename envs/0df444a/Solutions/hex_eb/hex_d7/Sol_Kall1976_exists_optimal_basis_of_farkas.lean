-- Prove2me | solution 1 for Kall1976.exists_optimal_basis_of_farkas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:31:41.50348+00:00
-- url     : https://prove2.me/submissions/41015151-e9a6-4730-b50d-75e263e7867a

import Theorems.hex_f8.hex_07.Thm_Polyhedral_farkas_lemma
import Theorems.hex_34.hex_8c.Thm_Polyhedral_lp_min_attained_basic
import Theorems.hex_b4.hex_8e.Thm_Polyhedral_lp_strong_duality
import Theorems.hex_f0.hex_19.Thm_LP_farkas

open Matrix

namespace Kall1976OptBasisAux

theorem dual_vertex_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (hrows : ∀ d : Fin m → ℝ, d ᵥ* A = 0 → d = 0) (S : Set (Fin n)) :
    ∀ (k : ℕ) (p : Fin m → ℝ), (Finset.univ.filter (fun j => (p ᵥ* A) j < c j)).card = k →
      (∀ j, (p ᵥ* A) j ≤ c j) → (∀ j ∈ S, (p ᵥ* A) j = c j) →
      ∃ p' : Fin m → ℝ, (∀ j, (p' ᵥ* A) j ≤ c j) ∧ (∀ j ∈ S, (p' ᵥ* A) j = c j) ∧
        Submodule.span ℝ ((fun j i => A i j) '' {j | (p' ᵥ* A) j = c j}) = ⊤ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p hk hp hS
  by_cases hspan : Submodule.span ℝ ((fun j i => A i j) '' {j | (p ᵥ* A) j = c j}) = ⊤
  · exact ⟨p, hp, hS, hspan⟩
  obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hspan)
  set d : Fin m → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hd
  have hfd : ∀ v, f v = v ⬝ᵥ d := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    simp [dotProduct, hd]
  have hfcol : ∀ j, f (fun i => A i j) = (d ᵥ* A) j := by
    intro j
    rw [hfd]
    simp [vecMul, dotProduct, mul_comm]
  have htight0 : ∀ j, (p ᵥ* A) j = c j → (d ᵥ* A) j = 0 := by
    intro j hj
    rw [← hfcol]
    have : (fun i => A i j) ∈ Submodule.span ℝ ((fun j i => A i j) '' {j | (p ᵥ* A) j = c j}) :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    exact hfle this
  have hd0 : d ≠ 0 := by
    intro h
    apply hf0
    ext v
    simp [hfd, h]
  have hdA : d ᵥ* A ≠ 0 := fun h => hd0 (hrows d h)
  obtain ⟨e, he_tight, j0, hj0⟩ : ∃ e : Fin m → ℝ,
      (∀ j, (p ᵥ* A) j = c j → (e ᵥ* A) j = 0) ∧ ∃ j, 0 < (e ᵥ* A) j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hdA
    rcases lt_or_gt_of_ne hj with h | h
    · refine ⟨-d, fun j hj => ?_, j, ?_⟩
      · simp [neg_vecMul, htight0 j hj]
      · simp only [neg_vecMul, Pi.neg_apply]; simpa using h
    · exact ⟨d, htight0, j, h⟩
  set K := Finset.univ.filter (fun j => 0 < (e ᵥ* A) j) with hKdef
  have hK : K.Nonempty := ⟨j0, by simp [hKdef, hj0]⟩
  obtain ⟨j1, hj1K, hmin⟩ := K.exists_min_image
    (fun j => (c j - (p ᵥ* A) j) / (e ᵥ* A) j) hK
  have hj1pos : 0 < (e ᵥ* A) j1 := by simpa [hKdef] using hj1K
  set s := (c j1 - (p ᵥ* A) j1) / (e ᵥ* A) j1 with hs
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr (hp j1)) hj1pos.le
  set p' := p + s • e with hp'
  have hp'A : ∀ j, (p' ᵥ* A) j = (p ᵥ* A) j + s * (e ᵥ* A) j := by
    intro j; simp [hp', add_vecMul, smul_vecMul]
  have hfeas' : ∀ j, (p' ᵥ* A) j ≤ c j := by
    intro j
    rw [hp'A]
    by_cases hj : 0 < (e ᵥ* A) j
    · have hjK : j ∈ K := by simp [hKdef, hj]
      have := (le_div_iff₀ hj).mp (hmin j hjK)
      linarith
    · push Not at hj
      have := mul_nonpos_of_nonneg_of_nonpos hs0 hj
      linarith [hp j]
  have hsub : ∀ j, (p ᵥ* A) j = c j → (p' ᵥ* A) j = c j := by
    intro j hj; rw [hp'A, he_tight j hj, hj]; ring
  have hj1' : (p' ᵥ* A) j1 = c j1 := by
    rw [hp'A, hs, div_mul_cancel₀ _ hj1pos.ne']; ring
  have hj1not : ¬ (p ᵥ* A) j1 = c j1 := by
    intro h; have := he_tight j1 h; linarith
  have hlt : (Finset.univ.filter (fun j => (p' ᵥ* A) j < c j)).card < k := by
    rw [← hk]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨j1, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_ne (hp j) (fun h => (hsub j h ▸ hj).false)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_ne (hp j1) hj1not
    · simp [hj1']
  exact ih _ hlt p' rfl hfeas' (fun j hj => hsub j (hS j hj))



end Kall1976OptBasisAux

open Kall1976OptBasisAux in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hfeas : ∀ u : Fin m → ℝ,
      (∀ j, 0 ≤ Matrix.mulVec A.transpose u j) → 0 ≤ dotProduct b u)
    (hbdd : ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) →
      Matrix.mulVec A w = 0 → 0 ≤ dotProduct c w)
    (hrank : ∃ τ : Fin m → Fin n, (A.submatrix id τ).det ≠ 0) :
    ∃ τ : Fin m → Fin n, StrictMono τ ∧ (A.submatrix id τ).det ≠ 0 ∧
      (∀ i, 0 ≤ Matrix.mulVec (A.submatrix id τ)⁻¹ b i) ∧
      (∀ j, 0 ≤ c j - ∑ k, c (τ k) * ((A.submatrix id τ)⁻¹ * A) k j) := by
  -- full row rank
  have hrows : ∀ d : Fin m → ℝ, d ᵥ* A = 0 → d = 0 := by
    obtain ⟨τ0, hτ0⟩ := hrank
    intro d hd
    apply Matrix.eq_zero_of_vecMul_eq_zero hτ0
    ext k
    have := congrFun hd (τ0 k)
    simpa [vecMul, dotProduct] using this
  -- primal feasibility
  have hP : ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ A.mulVec x = b := by
    rcases Polyhedral.farkas_lemma A b with ⟨⟨x, hx0, hx⟩, _⟩ | ⟨⟨p, hp0, hpb⟩, _⟩
    · exact ⟨x, fun j => hx0 j, hx⟩
    · exfalso
      have := hfeas p (fun j => hp0 j)
      rw [dotProduct_comm] at this
      linarith
  -- dual feasibility
  have hD : ∃ p : Fin m → ℝ, ∀ j, (p ᵥ* A) j ≤ c j := by
    by_contra hcon
    let a : Fin n → Module.Dual ℝ (Fin m → ℝ) := fun j => (LinearMap.proj j).comp A.vecMulLinear
    have ha : ∀ j p, a j p = (p ᵥ* A) j := fun j p => rfl
    have h1 : ¬ ∃ x : Fin m → ℝ, (∀ i, a i x ≤ c i) ∧
        ∀ j : Fin 0, (0 : Module.Dual ℝ (Fin m → ℝ)) x = (0 : Fin 0 → ℝ) j := by
      rintro ⟨x, hx, -⟩
      exact hcon ⟨x, fun j => by rw [← ha]; exact hx j⟩
    obtain ⟨y, z, hy0, hsum, hneg⟩ :=
      (LP.farkas a c (fun _ : Fin 0 => (0 : Module.Dual ℝ (Fin m → ℝ))) (0 : Fin 0 → ℝ)).mp h1
    have hAy : A *ᵥ y = 0 := by
      ext i
      have := LinearMap.congr_fun hsum (Pi.single i 1)
      simp [ha, vecMul, dotProduct, Pi.single_apply] at this
      simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have := hbdd y (fun j => hy0 j) hAy
    have hz : z ⬝ᵥ (0 : Fin 0 → ℝ) = 0 := by simp
    rw [hz, add_zero, dotProduct_comm] at hneg
    linarith
  obtain ⟨p0, hp0⟩ := hD
  -- boundedness
  have hweak : ∀ (p : Fin m → ℝ), (∀ j, (p ᵥ* A) j ≤ c j) → ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      A.mulVec x = b → p ⬝ᵥ b ≤ c ⬝ᵥ x := by
    intro p hp x hx0 hx
    rw [← hx, dotProduct_mulVec]
    simp only [dotProduct]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hp j) (hx0 j))
  obtain ⟨y0, hy00, hy0b, hy0opt, hy0ind⟩ := Polyhedral.lp_min_attained_basic A c b hP
    ⟨p0 ⬝ᵥ b, fun x hx0 hx => hweak p0 hp0 x hx0 hx⟩
  obtain ⟨p, hpfeas, -, hcs⟩ := Polyhedral.lp_strong_duality A c b y0 hy00 hy0b hy0opt
  have hpfeas' : ∀ j, (p ᵥ* A) j ≤ c j := fun j => by
    have := hpfeas j; rwa [mulVec_transpose] at this
  set S : Set (Fin n) := {j | y0 j ≠ 0} with hSdef
  have hpS : ∀ j ∈ S, (p ᵥ* A) j = c j := by
    intro j hj
    have := hcs j
    rw [mulVec_transpose] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hj
    · linarith
  obtain ⟨p', hp'feas, hp'S, hp'span⟩ :=
    dual_vertex_aux A c hrows S _ p rfl hpfeas' hpS
  set J : Set (Fin n) := {j | (p' ᵥ* A) j = c j} with hJdef
  set v : Fin n → (Fin m → ℝ) := fun j i => A i j with hv
  have hSJ : S ⊆ J := fun j hj => hp'S j hj
  obtain ⟨r, hrJ, hSr, hJspan, hrind⟩ := exists_linearIndepOn_extension hy0ind hSJ
  have hrspan : Submodule.span ℝ (v '' r) = ⊤ := by
    rw [eq_top_iff, ← hp'span]
    exact Submodule.span_le.mpr hJspan
  -- card r = m
  classical
  have hcard : r.toFinset.card = m := by
    have h1 := linearIndependent_iff_card_eq_finrank_span.mp hrind
    rw [Set.finrank] at h1
    have h2 : Set.range (fun x : r => v x) = v '' r := by ext; simp
    rw [h2, hrspan, finrank_top, Module.finrank_fin_fun] at h1
    rw [Set.toFinset_card]; exact h1
  set τe := r.toFinset.orderEmbOfFin hcard with hτe
  set τ : Fin m → Fin n := fun k => τe k with hτ
  have hτr : ∀ k, τ k ∈ r := fun k => by
    exact Set.mem_toFinset.mp (r.toFinset.orderEmbOfFin_mem hcard k)
  set B : Matrix (Fin m) (Fin m) ℝ := A.submatrix id τ with hB
  have hBunit : IsUnit B := by
    rw [← linearIndependent_cols_iff_isUnit]
    have hli : LinearIndependent ℝ (fun x : r => v x) := hrind
    have hinj : Function.Injective (fun k : Fin m => (⟨τ k, hτr k⟩ : r)) := by
      intro k1 k2 h
      have : τ k1 = τ k2 := by simpa using congrArg Subtype.val h
      exact τe.injective this
    have hcol : B.col = (fun x : r => v x) ∘ (fun k : Fin m => (⟨τ k, hτr k⟩ : r)) := by
      funext k i
      simp [Matrix.col, hB, hv]
    rw [hcol]
    exact hli.comp _ hinj
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
  refine ⟨τ, τe.strictMono, hBdet.ne_zero, ?_, ?_⟩
  · -- B⁻¹ b = y0 ∘ τ
    have hBy : B *ᵥ (fun k => y0 (τ k)) = b := by
      rw [← hy0b]
      ext i
      simp only [mulVec, dotProduct, hB]
      have hmap := r.toFinset.map_orderEmbOfFin_univ hcard
      calc ∑ k, A i (τ k) * y0 (τ k)
          = ∑ j ∈ Finset.map τe.toEmbedding Finset.univ, A i j * y0 j := by
            rw [Finset.sum_map]; rfl
        _ = ∑ j ∈ r.toFinset, A i j * y0 j := by rw [hmap]
        _ = ∑ j, A i j * y0 j := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj
            have : y0 j = 0 := by
              by_contra h
              exact hj (Set.mem_toFinset.mpr (hSr h))
            simp [this]
    have : B⁻¹ *ᵥ b = fun k => y0 (τ k) := by
      rw [← hBy, mulVec_mulVec, nonsing_inv_mul B hBdet, one_mulVec]
    intro i
    show 0 ≤ (B⁻¹ *ᵥ b) i
    rw [this]; exact hy00 _
  · intro j
    have hcB : (fun k => c (τ k)) = p' ᵥ* B := by
      ext k
      have := hrJ (hτr k)
      simp only [hJdef, Set.mem_ofPred_eq] at this
      rw [← this]
      simp [vecMul, dotProduct, hB]
    have : ∑ k, c (τ k) * (B⁻¹ * A) k j = (p' ᵥ* A) j := by
      have h1 : ∑ k, c (τ k) * (B⁻¹ * A) k j = ((fun k => c (τ k)) ᵥ* (B⁻¹ * A)) j := by
        simp [vecMul, dotProduct]
      rw [h1, hcB, vecMul_vecMul, mul_nonsing_inv_cancel_left B A hBdet]
    show 0 ≤ c j - ∑ k, c (τ k) * (B⁻¹ * A) k j
    rw [this]; linarith [hp'feas j]


