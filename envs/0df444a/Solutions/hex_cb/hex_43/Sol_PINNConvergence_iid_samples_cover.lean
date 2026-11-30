-- Prove2me | solution 1 for PINNConvergence.iid_samples_cover
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:21:37.130986+00:00
-- url     : https://prove2.me/submissions/b092e130-bd84-4aae-a751-c816c631aebc

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PINNConvergence_Basic

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem _root_.solution {d s : ℕ} (hs : 1 ≤ s) (X : Set (Rd d)) (hX : IsCompact X)
    (μ : Measure (Rd d)) (hμ1 : IsProbabilityMeasure μ) (hsupp : μ Xᶜ = 0)
    (ρ : Rd d → ENNReal) (hρ : Measurable ρ)
    (hμ : μ = ((Measure.hausdorffMeasure (s : ℝ)).restrict X).withDensity ρ)
    (hρpos : ∃ ρ₀ : ENNReal, 0 < ρ₀ ∧ ∀ x ∈ X, ρ₀ ≤ ρ x)
    (c : ℝ) (hc : 0 < c) (hpart : HasCubePartitions X μ c s) (N : ℕ) (hN : 1 ≤ N) :
    ENNReal.ofReal (1 - Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) ≤
      Measure.pi (fun _ : Fin N => μ)
        {xs | ∀ x ∈ X, ∃ j, dist x (xs j) ≤
          Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} := by
  haveI : IsProbabilityMeasure μ := hμ1
  let ε : ℝ := c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ge_one : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN_ge_one
  have hε_pos : 0 < ε := mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hN_pos _)
  have hp_eq : c * ε ^ s = 1 / Real.sqrt N := by
    rw [← Real.rpow_natCast ε s]
    dsimp [ε]
    rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hN_pos.le]
    have hexp1 : -(1 : ℝ) / s * s = -1 := div_mul_cancel₀ (-1) hs_ne
    have hexp2 : -(1 : ℝ) / (2 * s) * s = -(1 : ℝ) / 2 := by
      rw [← div_div, div_mul_cancel₀ _ hs_ne]
    rw [hexp1, hexp2, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
      neg_div, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hp_pos : 0 < c * ε ^ s := by
    rw [hp_eq]
    positivity
  have hp_le_one : c * ε ^ s ≤ 1 := by
    rw [hp_eq]
    exact div_le_one_of_le₀ hsqrtN_ge_one hsqrtN_pos.le
  obtain ⟨K, P, z, hP_meas, hP_disj, hP_union, hP_prop⟩ := hpart ε hε_pos hp_le_one
  have hK_mul : ENNReal.ofReal ((K : ℝ) * (c * ε ^ s)) ≤ 1 := by
    calc ENNReal.ofReal ((K : ℝ) * (c * ε ^ s))
      _ = ∑ _j : Fin K, ENNReal.ofReal (c * ε ^ s) := by
        simp [ENNReal.ofReal_mul (Nat.cast_nonneg K), nsmul_eq_mul]
      _ ≤ ∑ j : Fin K, μ (P j) := Finset.sum_le_sum fun j _ => (hP_prop j).2.2
      _ = μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), P j) :=
          (measure_biUnion_finset (fun i _ j _ hij => hP_disj hij) (fun j _ => hP_meas j)).symm
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hK_le : (K : ℝ) ≤ Real.sqrt N := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, hp_eq, mul_one_div,
      div_le_one hsqrtN_pos] at hK_mul
    exact hK_mul
  let ν : Measure (Fin N → Rd d) := Measure.pi (fun _ : Fin N => μ)
  let B : Fin K → Set (Fin N → Rd d) := fun k => Set.pi Set.univ (fun _ : Fin N => (P k)ᶜ)
  have hB_meas : ∀ k : Fin K, MeasurableSet (B k) :=
    fun k => MeasurableSet.univ_pi fun _ => (hP_meas k).compl
  have hB_prob : ∀ k : Fin K, ν (B k) ≤ ENNReal.ofReal ((1 - c * ε ^ s) ^ N) := by
    intro k
    dsimp [ν, B]
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_compl : μ ((P k)ᶜ) ≤ ENNReal.ofReal (1 - c * ε ^ s) := by
      rw [prob_compl_eq_one_sub (hP_meas k), ENNReal.ofReal_sub _ hp_pos.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left (hP_prop k).2.2 1
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr hp_le_one)]
    gcongr
  have hB_union : ν (⋃ k : Fin K, B k) ≤
      ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
    have h1 : (⋃ k : Fin K, B k) = ⋃ k ∈ (Finset.univ : Finset (Fin K)), B k := by simp
    rw [h1]
    calc ν (⋃ k ∈ (Finset.univ : Finset (Fin K)), B k)
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)), ν (B k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal ((1 - c * ε ^ s) ^ N) :=
          Finset.sum_le_sum fun k _ => hB_prob k
      _ = ENNReal.ofReal ((K : ℝ) * (1 - c * ε ^ s) ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
          rw [hp_eq]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hK_le (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
  have h_cube_dist : ∀ (z₀ x y : Rd d), x ∈ cube z₀ ε → y ∈ cube z₀ ε →
      dist x y ≤ Real.sqrt d * ε := by
    intro z₀ x y hx hy
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have h_coord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
      intro i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hxi : |x i - z₀ i| ≤ ε / 2 := hx i
      have hyi : |y i - z₀ i| ≤ ε / 2 := hy i
      have h_abs : |x i - y i| ≤ ε := by
        calc |x i - y i| = |(x i - z₀ i) - (y i - z₀ i)| := by rw [sub_sub_sub_cancel_right]
          _ ≤ |x i - z₀ i| + |y i - z₀ i| := abs_sub _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hxi hyi
          _ = ε := add_halves ε
      exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    calc Real.sqrt (∑ i : Fin d, ‖(x - y) i‖ ^ 2)
      _ ≤ Real.sqrt (∑ _i : Fin d, ε ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h_coord i)
      _ = Real.sqrt ((d : ℝ) * ε ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.sqrt d * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (ε ^ 2)
      _ = Real.sqrt d * ε := by rw [Real.sqrt_sq hε_pos.le]
  have h_sub : (⋃ k : Fin K, B k)ᶜ ⊆
      {xs : Fin N → Rd d | ∀ x ∈ X, ∃ j : Fin N, dist x (xs j) ≤
        Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} := by
    intro xs hxs x hx
    rw [← hP_union, Set.mem_iUnion] at hx
    obtain ⟨k, hxk⟩ := hx
    rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hxs
    have hxs_k : xs ∉ B k := hxs k
    dsimp [B] at hxs_k
    rw [Set.mem_univ_pi, not_forall] at hxs_k
    obtain ⟨j, hj⟩ := hxs_k
    rw [Set.mem_compl_iff, not_not] at hj
    refine ⟨j, ?_⟩
    rw [mul_assoc]
    exact h_cube_dist (z k) x (xs j) ((hP_prop k).2.1 hxk) ((hP_prop k).2.1 hj)
  calc ENNReal.ofReal (1 - Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N)
    _ = 1 - ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_sub 1 (mul_nonneg (Real.sqrt_nonneg N)
          (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
    _ ≤ 1 - ν (⋃ k : Fin K, B k) := tsub_le_tsub_left hB_union 1
    _ = ν ((⋃ k : Fin K, B k)ᶜ) := (prob_compl_eq_one_sub (MeasurableSet.iUnion hB_meas)).symm
    _ ≤ ν {xs | ∀ x ∈ X, ∃ j, dist x (xs j) ≤
          Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} :=
        measure_mono h_sub

end PINNConvergence
