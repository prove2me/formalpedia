-- Prove2me | solution 1 for NieYangPareto.mem_interior_iff_omega_neg
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:23:45.957879+00:00
-- url     : https://prove2.me/submissions/f9e0f96e-521e-4193-8225-dc076c51897c

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_51.hex_b0.Def_NieYangPareto_MOP_U
import Definitions.hex_70.hex_fb.Def_NieYangPareto_Programs
import Theorems.hex_dc.hex_e3.Thm_NieYangPareto_epigraph_eq_add_orthant

open NieYangPareto
open scoped Pointwise

namespace NieYangParetoM10

private lemma shift_pos_mem_interior {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I) {x : Fin n → ℝ} (hx : x ∈ P.K) {ε : ℝ} (hε : 0 < ε) :
    (fun i => P.obj x i + ε) ∈ interior (convexHull ℝ P.U) := by
  let W : Set (Fin m → ℝ) := {u | ∀ i, P.obj x i < u i}
  have hW_open : IsOpen W := by
    have : W = ⋂ i : Fin m, {u : Fin m → ℝ | P.obj x i < u i} := by
      ext u; simp [W]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hW_sub : W ⊆ convexHull ℝ P.U := by
    intro u hu
    exact subset_convexHull ℝ P.U ⟨x, hx, fun i => le_of_lt (hu i)⟩
  exact interior_maximal hW_sub hW_open (fun i => by linarith)

private lemma add_nonneg_mem_interior {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I) {u q : Fin m → ℝ}
    (hu : u ∈ interior (convexHull ℝ P.U)) (hq : 0 ≤ q) :
    u + q ∈ interior (convexHull ℝ P.U) := by
  have hU_add : ∀ a ∈ convexHull ℝ P.U, a + q ∈ convexHull ℝ P.U := by
    intro a ha
    rw [(epigraph_eq_add_orthant P).2] at ha ⊢
    rcases ha with ⟨b, hb, r, hr, rfl⟩
    refine ⟨b, hb, r + q, ?_, by ext i; simp; ring⟩
    intro i
    exact add_nonneg (hr i) (hq i)
  have hW_open : IsOpen ((· + q) '' interior (convexHull ℝ P.U)) :=
    (Homeomorph.addRight q).isOpenMap _ isOpen_interior
  have hW_sub : (· + q) '' interior (convexHull ℝ P.U) ⊆ convexHull ℝ P.U := by
    rintro _ ⟨a, ha, rfl⟩
    exact hU_add a (interior_subset ha)
  exact interior_maximal hW_sub hW_open ⟨u, hu, rfl⟩

end NieYangParetoM10

open NieYangParetoM10 in
theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I)
    (hK : (interior P.K).Nonempty) (hm : 0 < m) (v : Fin m → ℝ) :
    v ∈ interior (convexHull ℝ P.U) ↔ P.omegaStar v < 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← not_iff_not, not_lt]
  constructor
  · intro hv_not
    obtain ⟨x₀, hx₀_int⟩ := hK
    have hx₀ : x₀ ∈ P.K := interior_subset hx₀_int
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open
      (convex_convexHull ℝ P.U).interior isOpen_interior hv_not
    let w : Fin m → ℝ := fun i => f (Pi.single i 1)
    have hf_eq : ∀ u : Fin m → ℝ, f u = ∑ i : Fin m, w i * u i := by
      intro u
      have hu_decomp : u = ∑ i : Fin m, u i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hu₀ : (fun i => P.obj x₀ i + 1) ∈ interior (convexHull ℝ P.U) :=
      shift_pos_mem_interior P hx₀ zero_lt_one
    have hw_nonneg : ∀ i : Fin m, 0 ≤ w i := by
      intro i
      by_contra hneg
      push Not at hneg
      let c : ℝ := (f (fun j => P.obj x₀ j + 1) - f v) / (-w i) + 1
      have hc : 0 ≤ c := by
        have h1 : 0 < f (fun j => P.obj x₀ j + 1) - f v := sub_pos.mpr (hf _ hu₀)
        have h2 : 0 < -w i := neg_pos.mpr hneg
        positivity
      have hq : 0 ≤ c • Pi.single i (1 : ℝ) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [hc]
        · simp [hj]
      have hmem := add_nonneg_mem_interior P hu₀ hq
      have hlt := hf _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have heq : c * w i = -(f (fun j => P.obj x₀ j + 1) - f v) + w i := by
        dsimp [c]
        have hne : w i ≠ 0 := ne_of_lt hneg
        field_simp [hne]
      have hwi : w i = f (Pi.single i 1) := rfl
      rw [← hwi] at hlt
      linarith
    have hS_pos : 0 < ∑ i : Fin m, w i := by
      have hne : ∃ i : Fin m, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hfv : f v = 0 := by rw [hf_eq]; simp [hall]
        have hfu : f (fun i => P.obj x₀ i + 1) = 0 := by rw [hf_eq]; simp [hall]
        linarith [hf _ hu₀]
      rcases hne with ⟨i₀, hi₀⟩
      have hi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw_nonneg i₀) hi₀.symm
      exact lt_of_lt_of_le hi₀_pos
        (Finset.single_le_sum (fun i _ => hw_nonneg i) (Finset.mem_univ i₀))
    have hK_ineq : ∀ x ∈ P.K, 0 ≤ ∑ i : Fin m, w i * (P.obj x i - v i) := by
      intro x hx
      have hle : f v ≤ f (P.obj x) := by
        by_contra hlt
        push Not at hlt
        let ε : ℝ := (f v - f (P.obj x)) / (2 * ∑ i : Fin m, w i)
        have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
        have hmem := shift_pos_mem_interior P hx hε
        have hsep := hf _ hmem
        have hfeq : f (fun i => P.obj x i + ε) = f (P.obj x) + ε * ∑ i : Fin m, w i := by
          rw [hf_eq, hf_eq]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          ring
        rw [hfeq] at hsep
        have hmul : ε * ∑ i : Fin m, w i = (f v - f (P.obj x)) / 2 := by
          dsimp [ε]
          have hne : ∑ i : Fin m, w i ≠ 0 := ne_of_gt hS_pos
          field_simp [hne]
        linarith
      rw [hf_eq, hf_eq] at hle
      have : ∑ i : Fin m, w i * (P.obj x i - v i) =
          (∑ i : Fin m, w i * P.obj x i) - (∑ i : Fin m, w i * v i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    let S : ℝ := ∑ i : Fin m, w i
    let w' : Fin m → ℝ := fun i => w i / S
    have hfeas : ((0 : ℝ), w') ∈ P.feasible32 v := by
      refine ⟨?_, ?_, ?_⟩
      · have hsum : ∑ i : Fin m, w' i = 1 := by
          dsimp [w', S]
          rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
        linarith
      · intro i
        exact div_nonneg (hw_nonneg i) (le_of_lt hS_pos)
      · intro x hx
        have : ∑ i : Fin m, w' i * (P.obj x i - v i) =
            (∑ i : Fin m, w i * (P.obj x i - v i)) / S := by
          dsimp [w']
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this]
        exact div_nonneg (hK_ineq x hx) (le_of_lt hS_pos)
    exact le_sSup ⟨(0, w'), hfeas, rfl⟩
  · intro hω hv
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv
    rcases hv with ⟨r, hr, hball⟩
    let ε : ℝ := r / 2
    have hε : 0 < ε := half_pos hr
    let u₀ : Fin m → ℝ := fun i => v i - ε
    have hu₀_mem : u₀ ∈ convexHull ℝ P.U := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      rw [Real.dist_eq]
      dsimp [u₀]
      have : v i - ε - v i = -ε := by ring
      rw [this, abs_neg, abs_of_pos hε]
      dsimp [ε]
      linarith
    rw [(epigraph_eq_add_orthant P).2] at hu₀_mem
    rcases hu₀_mem with ⟨u, hu_conv, q, hq, huq⟩
    have hvu : ∀ i : Fin m, ε ≤ v i - u i := by
      intro i
      have hi : u i + q i = v i - ε := congrFun huq i
      have hqi : 0 ≤ q i := hq i
      linarith
    let M : ℝ := ∑ i : Fin m, (v i - u i)
    have hM_pos : 0 < M := by
      have i₀ : Fin m := ⟨0, hm⟩
      exact lt_of_lt_of_le hε
        (le_trans (hvu i₀)
          (Finset.single_le_sum (fun i _ => le_of_lt (lt_of_lt_of_le hε (hvu i))) (Finset.mem_univ i₀)))
    let δ : ℝ := ε / (2 * M)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hlt : ((-δ : ℝ) : EReal) < P.omegaStar v :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hδ)) hω
    unfold MOP.omegaStar at hlt
    rw [lt_sSup_iff] at hlt
    rcases hlt with ⟨_, ⟨⟨w₀, w⟩, hfeas, rfl⟩, hw₀⟩
    have hw₀' : -δ < w₀ := EReal.coe_lt_coe_iff.mp hw₀
    rcases hfeas with ⟨hsum1, hwle, hK_ge⟩
    have hconv_ge : 0 ≤ ∑ i : Fin m, w i * (u i - v i) := by
      let H : Set (Fin m → ℝ) := {z | 0 ≤ ∑ i : Fin m, w i * (z i - v i)}
      have hH_conv : Convex ℝ H := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        change 0 ≤ ∑ i : Fin m, w i * ((a • z₁ + b • z₂) i - v i)
        have : ∑ i : Fin m, w i * ((a • z₁ + b • z₂) i - v i) =
            a * (∑ i : Fin m, w i * (z₁ i - v i)) + b * (∑ i : Fin m, w i * (z₂ i - v i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hv1 : v i = (a + b) * v i := by rw [hab, one_mul]
          calc w i * (a * z₁ i + b * z₂ i - v i)
              = w i * (a * z₁ i + b * z₂ i - (a + b) * v i) := by rw [← hv1]
            _ = a * (w i * (z₁ i - v i)) + b * (w i * (z₂ i - v i)) := by ring
        rw [this]
        exact add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
      have hsub : P.obj '' P.K ⊆ H := by
        rintro _ ⟨x, hx, rfl⟩
        exact hK_ge x hx
      exact convexHull_min hsub hH_conv hu_conv
    have hsum_ge : ∑ i : Fin m, (w i + δ) * ε ≤ ∑ i : Fin m, (w i + δ) * (v i - u i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hwi : 0 ≤ w i + δ := by linarith [hwle i]
      exact mul_le_mul_of_nonneg_left (hvu i) hwi
    have hLHS : ∑ i : Fin m, (w i + δ) * ε = (1 + (m : ℝ) * δ) * ε := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hsw : ∑ i : Fin m, w i = 1 := by linarith
      rw [hsw]
    have hRHS : ∑ i : Fin m, (w i + δ) * (v i - u i) =
        -(∑ i : Fin m, w i * (u i - v i)) + δ * M := by
      dsimp [M]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hδM : δ * M = ε / 2 := by
      dsimp [δ]
      have hne : M ≠ 0 := ne_of_gt hM_pos
      field_simp [hne]
    have hmδ : 0 ≤ ((m : ℝ) * δ) * ε := by positivity
    nlinarith
