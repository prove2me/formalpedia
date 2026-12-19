-- Prove2me | solution 1 for KellyLossNetworks.Primal.rank_unique
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:07:54.319732+00:00
-- url     : https://prove2.me/submissions/4bffcdbd-01c0-4683-ad7d-b29fc8c7d8a6

import Mathlib
import Definitions.hex_86.hex_29.Def_KellyLossNetworks_Primal_Problem

open KellyLossNetworks.Primal Matrix

private theorem dual_exists_aux {J R : ℕ} (A : Fin J → Fin R → ℕ)
    (ν : Fin R → ℝ) (C : Fin J → ℕ) (hν : ∀ r, 0 < ν r)
    (hC : ∀ j, 1 ≤ C j) :
    ConvexOn ℝ {y : Fin J → ℝ | ∀ j, 0 ≤ y j}
      (KellyStochasticNetworks.dualObjective A ν C) ∧
    ∃ y : Fin J → ℝ, IsDualOpt A ν C y := by
  have hcone : Convex ℝ {y : Fin J → ℝ | ∀ j, 0 ≤ y j} := by
    intro x hx y hy a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  have hconv : ConvexOn ℝ {y : Fin J → ℝ | ∀ j, 0 ≤ y j}
      (KellyStochasticNetworks.dualObjective A ν C) := by
    -- each exponential term is convex
    have hexp : ∀ r, ConvexOn ℝ (Set.univ : Set (Fin J → ℝ))
        (fun y : Fin J → ℝ => ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) := by
      intro r
      let L : (Fin J → ℝ) →ₗ[ℝ] ℝ :=
        -(∑ j : Fin J, (A j r : ℝ) • LinearMap.proj j)
      have h1 := (convexOn_exp.comp_linearMap L)
      have h2 := h1.smul (hν r).le
      rw [Set.preimage_univ] at h2
      have hf : (fun y : Fin J → ℝ => ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) =
          fun x => ν r • (Real.exp ∘ ⇑L) x := by
        funext y
        simp [L, Finset.sum_apply, mul_comm]
      rw [hf]
      exact h2
    have hlin : ConvexOn ℝ (Set.univ : Set (Fin J → ℝ))
        (fun y : Fin J → ℝ => ∑ j, y j * (C j : ℝ)) := by
      let L : (Fin J → ℝ) →ₗ[ℝ] ℝ := ∑ j : Fin J, (C j : ℝ) • LinearMap.proj j
      have h1 := L.convexOn convex_univ
      have hf : (fun y : Fin J → ℝ => ∑ j, y j * (C j : ℝ)) = ⇑L := by
        funext y
        simp [L, Finset.sum_apply, mul_comm]
      rw [hf]
      exact h1
    have hsum : ConvexOn ℝ (Set.univ : Set (Fin J → ℝ))
        (fun y : Fin J → ℝ => ∑ r, ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) := by
      have key : ∀ t : Finset (Fin R), ConvexOn ℝ (Set.univ : Set (Fin J → ℝ))
          (fun y : Fin J → ℝ => ∑ r ∈ t, ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set (Fin J → ℝ))))
        | insert a t ha ih =>
          have h3 := (hexp a).add ih
          have e : (fun y : Fin J → ℝ => ∑ r ∈ insert a t, ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) =
              (fun y : Fin J → ℝ => ν a * Real.exp (-∑ j, y j * (A j a : ℝ))) +
              (fun y : Fin J → ℝ => ∑ r ∈ t, ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) := by
            funext y
            simp [Finset.sum_insert ha]
          rw [e]
          exact h3
      exact key Finset.univ
    have := (hsum.add hlin).subset (Set.subset_univ _) hcone
    exact this
  refine ⟨hconv, ?_⟩
  set D := KellyStochasticNetworks.dualObjective A ν C with hD
  have hcont : Continuous D := by
    show Continuous (KellyStochasticNetworks.dualObjective A ν C)
    unfold KellyStochasticNetworks.dualObjective
    fun_prop
  have hD0 : D 0 = ∑ r, ν r := by
    simp [hD, KellyStochasticNetworks.dualObjective]
  set M : ℝ := ∑ r, ν r with hM
  have hMnn : 0 ≤ M := Finset.sum_nonneg (fun r _ => (hν r).le)
  have hlow : ∀ z : Fin J → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j ≤ D z := by
    intro z hz
    have h1 : 0 ≤ ∑ r, ν r * Real.exp (-∑ j, z j * (A j r : ℝ)) :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (hν r).le (Real.exp_pos _).le)
    have h2 : ∑ j, z j ≤ ∑ j, z j * (C j : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have : (1 : ℝ) ≤ (C j : ℝ) := by exact_mod_cast hC j
      nlinarith [hz j]
    simp only [hD, KellyStochasticNetworks.dualObjective]
    linarith
  let K : Set (Fin J → ℝ) := {z | (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ M}
  have hKc : IsCompact K := by
    apply (isCompact_Icc (a := (0 : Fin J → ℝ)) (b := fun _ => M)).of_isClosed_subset
    · have hc1 : IsClosed {z : Fin J → ℝ | ∀ j, 0 ≤ z j} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
      have hc2 : IsClosed {z : Fin J → ℝ | ∑ j, z j ≤ M} :=
        isClosed_le (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const
      exact hc1.inter hc2
    · intro z hz
      refine ⟨fun j => hz.1 j, fun j => ?_⟩
      have : z j ≤ ∑ i, z i := Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ j)
      exact le_trans this hz.2
  have hK0 : (0 : Fin J → ℝ) ∈ K := ⟨fun j => le_refl _, by simpa using hMnn⟩
  obtain ⟨y, hyK, hymin⟩ := hKc.exists_isMinOn ⟨0, hK0⟩ hcont.continuousOn
  refine ⟨y, hyK.1, fun z hz => ?_⟩
  by_cases hzK : z ∈ K
  · exact hymin hzK
  · have hzM : M < ∑ j, z j := by
      by_contra h
      exact hzK ⟨hz, not_lt.mp h⟩
    have := hlow z hz
    have h0 : D y ≤ D 0 := hymin hK0
    linarith

theorem solution {J R : ℕ} (A : Fin J → Fin R → ℕ)
    (ν : Fin R → ℝ) (C : Fin J → ℕ) (hν : ∀ r, 0 < ν r)
    (hC : ∀ j, 1 ≤ C j)
    (hrank : (Matrix.of fun j r => (A j r : ℝ)).rank = J) :
    StrictConvexOn ℝ {y : Fin J → ℝ | ∀ j, 0 ≤ y j}
      (KellyStochasticNetworks.dualObjective A ν C) ∧
    ∃! y : Fin J → ℝ, IsDualOpt A ν C y := by
  have hinj : ∀ y : Fin J → ℝ, (∀ r, ∑ j, y j * (A j r : ℝ) = 0) → y = 0 := by
    intro y hy
    set M : Matrix (Fin J) (Fin R) ℝ := Matrix.of fun j r => (A j r : ℝ) with hM
    have h1 : Mᵀ.rank = J := by rw [Matrix.rank_transpose]; exact hrank
    have h2 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    have h3 : Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) = J := h1
    simp only [Module.finrank_fin_fun] at h2
    have h4 : Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
    have h5 : LinearMap.ker Mᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h4
    have h6 : y ∈ LinearMap.ker Mᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      funext r
      simpa [Matrix.vecMul, dotProduct, hM] using hy r
    rw [h5] at h6
    simpa using h6
  have hstrict : StrictConvexOn ℝ {y : Fin J → ℝ | ∀ j, 0 ≤ y j}
      (KellyStochasticNetworks.dualObjective A ν C) := by
    refine ⟨(dual_exists_aux A ν C hν hC).1.1, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    have hs : ∀ (r : Fin R), ∑ j, (a • x + b • y) j * (A j r : ℝ) =
        a * ∑ j, x j * (A j r : ℝ) + b * ∑ j, y j * (A j r : ℝ) := by
      intro r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    have hl : ∑ j, (a • x + b • y) j * (C j : ℝ) =
        a * ∑ j, x j * (C j : ℝ) + b * ∑ j, y j * (C j : ℝ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    have hle : ∀ r : Fin R, ν r * Real.exp (-∑ j, (a • x + b • y) j * (A j r : ℝ)) ≤
        a * (ν r * Real.exp (-∑ j, x j * (A j r : ℝ))) +
          b * (ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) := by
      intro r
      have h := convexOn_exp.2 (Set.mem_univ (-∑ j, x j * (A j r : ℝ)))
        (Set.mem_univ (-∑ j, y j * (A j r : ℝ))) ha.le hb.le hab
      simp only [smul_eq_mul] at h
      rw [hs r]
      have h' : Real.exp (-(a * ∑ j, x j * (A j r : ℝ) + b * ∑ j, y j * (A j r : ℝ))) ≤
          a * Real.exp (-∑ j, x j * (A j r : ℝ)) + b * Real.exp (-∑ j, y j * (A j r : ℝ)) := by
        have e : -(a * ∑ j, x j * (A j r : ℝ) + b * ∑ j, y j * (A j r : ℝ)) =
            a * (-∑ j, x j * (A j r : ℝ)) + b * (-∑ j, y j * (A j r : ℝ)) := by ring
        rw [e]; exact h
      nlinarith [hν r]
    have hex : ∃ r : Fin R, ∑ j, x j * (A j r : ℝ) ≠ ∑ j, y j * (A j r : ℝ) := by
      by_contra hcon
      push Not at hcon
      apply hxy
      have : x - y = 0 := by
        apply hinj
        intro r
        have := hcon r
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        linarith
      exact sub_eq_zero.mp this
    obtain ⟨r0, hr0⟩ := hex
    have hlt : ν r0 * Real.exp (-∑ j, (a • x + b • y) j * (A j r0 : ℝ)) <
        a * (ν r0 * Real.exp (-∑ j, x j * (A j r0 : ℝ))) +
          b * (ν r0 * Real.exp (-∑ j, y j * (A j r0 : ℝ))) := by
      have h := strictConvexOn_exp.2 (Set.mem_univ (-∑ j, x j * (A j r0 : ℝ)))
        (Set.mem_univ (-∑ j, y j * (A j r0 : ℝ))) (by intro h; apply hr0; linarith) ha hb hab
      simp only [smul_eq_mul] at h
      rw [hs r0]
      have e : -(a * ∑ j, x j * (A j r0 : ℝ) + b * ∑ j, y j * (A j r0 : ℝ)) =
          a * (-∑ j, x j * (A j r0 : ℝ)) + b * (-∑ j, y j * (A j r0 : ℝ)) := by ring
      rw [e]
      nlinarith [hν r0]
    have hsum : ∑ r, ν r * Real.exp (-∑ j, (a • x + b • y) j * (A j r : ℝ)) <
        ∑ r, (a * (ν r * Real.exp (-∑ j, x j * (A j r : ℝ))) +
          b * (ν r * Real.exp (-∑ j, y j * (A j r : ℝ)))) :=
      Finset.sum_lt_sum (fun r _ => hle r) ⟨r0, Finset.mem_univ _, hlt⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    simp only [KellyStochasticNetworks.dualObjective]
    rw [hl]
    linarith
  refine ⟨hstrict, ?_⟩
  obtain ⟨y, hy⟩ := (dual_exists_aux A ν C hν hC).2
  refine ⟨y, hy, fun z hz => ?_⟩
  by_contra hne
  have hmid : ((1/2 : ℝ) • z + (1/2 : ℝ) • y) ∈ {y : Fin J → ℝ | ∀ j, 0 ≤ y j} := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hz.1 j, hy.1 j]
  have h1 := hstrict.2 (show z ∈ {y : Fin J → ℝ | ∀ j, 0 ≤ y j} from hz.1)
    (show y ∈ {y : Fin J → ℝ | ∀ j, 0 ≤ y j} from hy.1) hne (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h2 := hy.2 _ hmid
  have h3 := hz.2 y hy.1
  have h4 := hy.2 z hz.1
  simp only [smul_eq_mul] at h1
  linarith
