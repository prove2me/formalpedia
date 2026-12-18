-- Prove2me | solution 1 for AuctionDualityCert.section_3_1_flow_construction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:23:01.286993+00:00
-- url     : https://prove2.me/submissions/578a030b-97e6-4696-84e3-58b01b9a1193

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_68.hex_f5.Def_AuctionDualityCert_Chain

open Matrix DSICCompComp.Supplement AuctionDualityCert

namespace ADCChain

section generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- a substochastic-with-leak matrix: if `x = Pᵀ x` then `x = 0` -/
theorem fix_eq_zero (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (x : ι → ℝ) (hx : x = Pᵀ *ᵥ x) : x = 0 := by
  have habs : ∀ u, |x u| ≤ ∑ w, P w u * |x w| := by
    intro u
    have : x u = ∑ w, P w u * x w := by
      conv_lhs => rw [hx]
      simp [mulVec, dotProduct, transpose_apply]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [abs_mul, abs_of_nonneg (hP w u)]
  have hsum : ∑ u, |x u| ≤ (1 - ε) * ∑ u, |x u| := by
    calc ∑ u, |x u| ≤ ∑ u, ∑ w, P w u * |x w| := Finset.sum_le_sum (fun u _ => habs u)
      _ = ∑ w, |x w| * ∑ u, P w u := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ ∑ w, |x w| * (1 - ε) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hrow w) (abs_nonneg _))
      _ = (1 - ε) * ∑ u, |x u| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h0 : ∑ u, |x u| ≤ 0 := by
    have := Finset.sum_nonneg (fun u (_ : u ∈ Finset.univ) => abs_nonneg (x u))
    nlinarith
  funext u
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => abs_nonneg (x u))).1
    (le_antisymm h0 (Finset.sum_nonneg (fun u _ => abs_nonneg (x u)))) u (Finset.mem_univ u)
  simpa using this

theorem isUnit_one_sub (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) : IsUnit (1 - Pᵀ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h : (1 - Pᵀ) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have : x - y = Pᵀ *ᵥ (x - y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
    exact sub_eq_zero.1 h
  exact sub_eq_zero.1 (fix_eq_zero P ε hε hP hrow _ this)

theorem solve_eq (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (ν : ι → ℝ) :
    (1 - Pᵀ)⁻¹ *ᵥ ν = ν + Pᵀ *ᵥ ((1 - Pᵀ)⁻¹ *ᵥ ν) := by
  have hu := isUnit_one_sub P ε hε hP hrow
  have hdet : IsUnit (1 - Pᵀ).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have h1 : (1 - Pᵀ) *ᵥ ((1 - Pᵀ)⁻¹ *ᵥ ν) = ν := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  exact sub_eq_iff_eq_add.1 h1

theorem solve_unique (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (ν μ : ι → ℝ) (hμ : μ = ν + Pᵀ *ᵥ μ) :
    μ = (1 - Pᵀ)⁻¹ *ᵥ ν := by
  have h2 := solve_eq P ε hε hP hrow ν
  set μ0 := (1 - Pᵀ)⁻¹ *ᵥ ν
  have : μ - μ0 = Pᵀ *ᵥ (μ - μ0) := by
    rw [Matrix.mulVec_sub]
    nth_rewrite 1 [hμ]; nth_rewrite 1 [h2]; abel
  exact sub_eq_zero.1 (fix_eq_zero P ε hε hP hrow _ this)

theorem solve_nonneg (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (ν μ : ι → ℝ) (hν : ∀ u, 0 ≤ ν u)
    (hμ : μ = ν + Pᵀ *ᵥ μ) : ∀ u, 0 ≤ μ u := by
  classical
  by_contra hneg
  push Not at hneg
  set N := Finset.univ.filter (fun u => μ u < 0) with hN
  have hNne : N.Nonempty := by
    obtain ⟨u, hu⟩ := hneg; exact ⟨u, by simp [hN, hu]⟩
  have hcomp : ∀ u, μ u = ν u + ∑ w, P w u * μ w := by
    intro u
    conv_lhs => rw [hμ]
    simp [mulVec, dotProduct, transpose_apply]
  have hlow : ∀ u, ∑ w ∈ N, P w u * μ w ≤ μ u := by
    intro u
    rw [hcomp u]
    have : ∑ w ∈ N, P w u * μ w ≤ ∑ w, P w u * μ w := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => μ w < 0)]
      have : 0 ≤ ∑ w ∈ Finset.univ.filter (fun w => ¬ μ w < 0), P w u * μ w :=
        Finset.sum_nonneg (fun w hw => mul_nonneg (hP w u) (by simp at hw; linarith))
      rw [hN]; linarith
    linarith [hν u]
  set S := ∑ u ∈ N, μ u
  have hS : S < 0 := Finset.sum_neg (fun u hu => by simp [hN] at hu; exact hu) hNne
  have hge : (1 - ε) * S ≤ S := by
    calc (1 - ε) * S = ∑ w ∈ N, μ w * (1 - ε) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ w ∈ N, μ w * ∑ u ∈ N, P w u := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hw' : μ w < 0 := by simp [hN] at hw; exact hw
          have : ∑ u ∈ N, P w u ≤ 1 - ε :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun u _ _ => hP w u)).trans (hrow w)
          nlinarith
      _ = ∑ u ∈ N, ∑ w ∈ N, P w u * μ w := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ S := Finset.sum_le_sum (fun u _ => hlow u)
  nlinarith

end generic

variable {n m : ℕ} (E : FiniteSetting n m)

theorem chainInflow_nonneg (i : Fin n) (v : (k : Fin n) → E.S k) (u : E.S i) :
    0 ≤ chainInflow E i v u := by
  unfold chainInflow jointPMF
  exact Finset.prod_nonneg (fun k _ => (E.f_pos k _).le)

theorem chainInflow_update (i : Fin n) (v : (k : Fin n) → E.S k) (u : E.S i) :
    chainInflow E i (Function.update v i u) = chainInflow E i v := by
  funext w; simp [chainInflow, Function.update_idem]

theorem main {n m : ℕ} (E : FiniteSetting n m)
    (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
    (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ i v u w, 0 ≤ P i v u w) (hrow : ∀ i v u, ∑ w, P i v u w = 1 - al i v u)
    (hal : ∀ i v u, ε ≤ al i v u)
    (hdep : ∀ i v u, P i (Function.update v i u) = P i v ∧ al i (Function.update v i u) = al i v) :
    (∀ i v, IsUnit (1 - (P i v)ᵀ)) ∧
      (∀ i v, chainOutflow E P i v = chainInflow E i v + (P i v)ᵀ *ᵥ chainOutflow E P i v) ∧
      (∀ i v (μ : E.S i → ℝ), μ = chainInflow E i v + (P i v)ᵀ *ᵥ μ → μ = chainOutflow E P i v) ∧
      (∀ i v u, 0 ≤ chainOutflow E P i v u) ∧
      (∀ i v w, 0 ≤ chainDual E P al i v w) ∧
      FlowConservation E (chainDual E P al) := by
  have hrow' : ∀ i v u, ∑ w, P i v u w ≤ 1 - ε := fun i v u => by rw [hrow]; linarith [hal i v u]
  have h1 : ∀ i v, IsUnit (1 - (P i v)ᵀ) := fun i v => isUnit_one_sub _ ε hε0 (hP i v) (hrow' i v)
  have h2 : ∀ i v, chainOutflow E P i v = chainInflow E i v + (P i v)ᵀ *ᵥ chainOutflow E P i v :=
    fun i v => solve_eq _ ε hε0 (hP i v) (hrow' i v) _
  have h4 : ∀ i v u, 0 ≤ chainOutflow E P i v u := fun i v =>
    solve_nonneg _ ε hε0 (hP i v) (hrow' i v) _ _ (chainInflow_nonneg E i v) (h2 i v)
  have hal0 : ∀ i v u, 0 ≤ al i v u := fun i v u => by linarith [hal i v u]
  refine ⟨h1, h2, fun i v μ hμ => solve_unique _ ε hε0 (hP i v) (hrow' i v) _ _ hμ, h4, ?_, ?_⟩
  · intro i v w
    cases w with
    | none => exact mul_nonneg (h4 i v _) (hal0 i v _)
    | some w => exact mul_nonneg (h4 i v _) (hP i v _ _)
  · intro i v
    have hout : ∀ u, chainOutflow E P i (Function.update v i u) = chainOutflow E P i v := by
      intro u; simp only [chainOutflow, chainInflow_update, (hdep i v u).1]
    rw [Fintype.sum_option]
    simp only [chainDual, Function.update_self, hout, (hdep i v _).1]
    rw [← Finset.mul_sum, ← mul_add, hrow, show al i v (v i) + (1 - al i v (v i)) = 1 by ring, mul_one]
    conv_lhs => rw [h2 i v]
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, chainInflow,
      Function.update_eq_self]
    congr 1
    exact Finset.sum_congr rfl (fun u _ => by ring)

end ADCChain

open Matrix DSICCompComp.Supplement AuctionDualityCert

theorem solution {n m : ℕ} (E : FiniteSetting n m)
    (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
    (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ i v u w, 0 ≤ P i v u w) (hrow : ∀ i v u, ∑ w, P i v u w = 1 - al i v u)
    (hal : ∀ i v u, ε ≤ al i v u)
    (hdep : ∀ i v u, P i (Function.update v i u) = P i v ∧ al i (Function.update v i u) = al i v) :
    (∀ i v, IsUnit (1 - (P i v)ᵀ)) ∧
      (∀ i v, chainOutflow E P i v = chainInflow E i v + (P i v)ᵀ *ᵥ chainOutflow E P i v) ∧
      (∀ i v (μ : E.S i → ℝ), μ = chainInflow E i v + (P i v)ᵀ *ᵥ μ → μ = chainOutflow E P i v) ∧
      (∀ i v u, 0 ≤ chainOutflow E P i v u) ∧
      (∀ i v w, 0 ≤ chainDual E P al i v w) ∧
      FlowConservation E (chainDual E P al) :=
  ADCChain.main E P al ε hε0 hε1 hP hrow hal hdep
