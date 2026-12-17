-- Prove2me | solution 1 for WeldedTreeHard.observation_2_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:43:30.767122+00:00
-- url     : https://prove2.me/submissions/66274357-6d0c-45c3-be02-51f78311bf0f

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

open WeldedTreeHard

private lemma inner_ket_ket {X : Type*} [Fintype X] [DecidableEq X] (a a' : X) :
    inner ℂ (WeldedPath.ket a) (WeldedPath.ket a') = if a = a' then (1 : ℂ) else 0 := by
  simp [WeldedPath.ket, EuclideanSpace.inner_single_left]

private lemma inner_unif {X : Type*} [Fintype X] [DecidableEq X] (A A' : Finset X) :
    inner ℂ (unifState A) (unifState A') =
      ((((A ∩ A').card : ℝ) / (Real.sqrt A.card * Real.sqrt A'.card) : ℝ) : ℂ) := by
  unfold unifState
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, inner_ket_ket]
  have h1 : ∀ a ∈ A, (∑ x ∈ A', if a = x then (1 : ℂ) else 0) = if a ∈ A' then 1 else 0 := by
    intro a _
    rw [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, Finset.filter_mem_eq_inter]
  push_cast
  simp only [Complex.conj_ofReal, map_inv₀]
  field_simp

private lemma norm_unif {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (hA : 0 < A.card) : ‖unifState A‖ = 1 := by
  have h := inner_unif A A
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA
  rw [Finset.inter_self, Real.mul_self_sqrt hpos.le, div_self hpos.ne'] at h
  have h2 : ‖unifState A‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]
    show ((1 : ℝ) : ℂ).re = 1
    simp
  have h3 := norm_nonneg (unifState A)
  nlinarith

theorem solution {X : Type*} [Fintype X] [DecidableEq X] (A A' : Finset X) (b c : ℝ)
    (hc : 0 < c) (hA : c ≤ A.card) (hA' : c ≤ A'.card) (hb : (((A ∪ A') \ (A ∩ A')).card : ℝ) ≤ b) :
    ‖unifState A - unifState A'‖ ≤ Real.sqrt (b / c) ∧
      ∀ I : X, inner ℂ (WeldedPath.ket I) (unifState A) = 0 →
        inner ℂ (WeldedPath.ket I) (unifState A') = 0 →
        ‖pCF (unifState A) (WeldedPath.ket I) - pCF (unifState A') (WeldedPath.ket I)‖ ≤
          2 * Real.sqrt (b / c) := by
  have hApos : 0 < A.card := by
    have : (0 : ℝ) < A.card := lt_of_lt_of_le hc hA
    exact_mod_cast this
  have hA'pos : 0 < A'.card := by
    have : (0 : ℝ) < A'.card := lt_of_lt_of_le hc hA'
    exact_mod_cast this
  set ψ := unifState A with hψ
  set ψ' := unifState A' with hψ'
  have hn : ‖ψ‖ = 1 := norm_unif A hApos
  have hn' : ‖ψ'‖ = 1 := norm_unif A' hA'pos
  set k : ℝ := ((A ∩ A').card : ℝ) with hk
  set p : ℝ := Real.sqrt A.card with hp
  set q : ℝ := Real.sqrt A'.card with hq
  have hinner : inner ℂ ψ ψ' = ((k / (p * q) : ℝ) : ℂ) := inner_unif A A'
  have hinner' : inner ℂ ψ' ψ = ((k / (p * q) : ℝ) : ℂ) := by
    rw [hψ, hψ', inner_unif A' A, Finset.inter_comm, mul_comm (Real.sqrt (A'.card : ℝ))]
  -- the squared distance
  have hdist : ‖ψ - ψ'‖ ^ 2 = 2 - 2 * (k / (p * q)) := by
    rw [norm_sub_sq (𝕜 := ℂ), hn, hn', hinner]
    show (1 : ℝ) ^ 2 - 2 * (((k / (p * q) : ℝ) : ℂ)).re + 1 ^ 2 = _
    rw [Complex.ofReal_re]
    ring
  -- combinatorics of the symmetric difference
  have hsd : (((A ∪ A') \ (A ∩ A')).card : ℝ) = A.card + A'.card - 2 * k := by
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left.trans (Finset.subset_union_left) : A ∩ A' ⊆ A ∪ A')
    have h2 := Finset.card_union_add_card_inter A A'
    have h1' : (((A ∪ A') \ (A ∩ A')).card : ℝ) + k = ((A ∪ A').card : ℝ) := by
      rw [hk]; exact_mod_cast h1
    have h2' : ((A ∪ A').card : ℝ) + k = A.card + A'.card := by
      rw [hk]; exact_mod_cast h2
    linarith
  have hkA : k ≤ A.card := by
    rw [hk]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hkA' : k ≤ A'.card := by
    rw [hk]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hp2 : p ^ 2 = A.card := Real.sq_sqrt (Nat.cast_nonneg _)
  have hq2 : q ^ 2 = A'.card := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hA)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hA')
  have hpq : c ≤ p * q := by
    have h1 : c ^ 2 ≤ (p * q) ^ 2 := by
      rw [mul_pow, hp2, hq2]
      nlinarith
    nlinarith [mul_pos hp0 hq0]
  have hkey : 2 - 2 * (k / (p * q)) ≤ b / c := by
    have hpq0 : 0 < p * q := mul_pos hp0 hq0
    have hnum : 0 ≤ p ^ 2 + q ^ 2 - 2 * k := by rw [hp2, hq2]; linarith
    calc 2 - 2 * (k / (p * q)) = (2 * (p * q) - 2 * k) / (p * q) := by
          field_simp
      _ ≤ (p ^ 2 + q ^ 2 - 2 * k) / (p * q) := by
          apply div_le_div_of_nonneg_right _ hpq0.le
          nlinarith [sq_nonneg (p - q)]
      _ ≤ (p ^ 2 + q ^ 2 - 2 * k) / c := div_le_div_of_nonneg_left hnum hc hpq
      _ ≤ b / c := by
          apply div_le_div_of_nonneg_right _ hc.le
          rw [hp2, hq2, ← hsd]
          exact hb
  have hpart1 : ‖ψ - ψ'‖ ≤ Real.sqrt (b / c) := by
    rw [← Real.sqrt_sq (norm_nonneg (ψ - ψ'))]
    exact Real.sqrt_le_sqrt (hdist ▸ hkey)
  refine ⟨hpart1, ?_⟩
  intro I hI hI'
  set φ := WeldedPath.ket I with hφ
  have hφn : ‖φ‖ = 1 := by
    rw [hφ, WeldedPath.ket, EuclideanSpace.norm_single, norm_one]
  have hψφ : inner ℂ ψ φ = 0 := by rw [← inner_conj_symm, hI, map_zero]
  have hψ'φ : inner ℂ ψ' φ = 0 := by rw [← inner_conj_symm, hI', map_zero]
  set δ := ψ - ψ' with hδ
  set t := ψ + ψ' - (2 : ℂ) • φ with ht
  -- the operator in rank-one form
  have hT : ∀ x, (pCF ψ φ - pCF ψ' φ) x =
      (-(1 / 2 : ℂ)) • (inner ℂ δ x • t + inner ℂ t x • δ) := by
    intro x
    simp only [pCF, ketBra, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.one_apply,
      hδ, ht, inner_sub_left, inner_add_left, inner_smul_left]
    simp only [map_ofNat]
    module
  -- orthogonality of t and δ
  have htδ : inner ℂ t δ = 0 := by
    rw [ht, hδ]
    simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hn, hn', hinner, hinner', hI, hI']
    simp
    ring
  -- norm of t
  have ht2 : ‖t‖ ^ 2 ≤ 8 := by
    have horth : inner ℂ (ψ + ψ') ((2 : ℂ) • φ) = 0 := by
      rw [inner_smul_right, inner_add_left, hψφ, hψ'φ]
      simp
    have h1 : ‖t‖ ^ 2 = ‖ψ + ψ'‖ ^ 2 + ‖(2 : ℂ) • φ‖ ^ 2 := by
      rw [ht, norm_sub_sq (𝕜 := ℂ), horth]
      simp
    have h2 : ‖ψ + ψ'‖ ≤ 2 := by
      calc ‖ψ + ψ'‖ ≤ ‖ψ‖ + ‖ψ'‖ := norm_add_le _ _
        _ = 2 := by rw [hn, hn']; norm_num
    have h3 : ‖(2 : ℂ) • φ‖ = 2 := by
      rw [norm_smul, hφn]; norm_num
    rw [h1, h3]
    nlinarith [norm_nonneg (ψ + ψ')]
  -- operator bound
  have hbound : ‖pCF ψ φ - pCF ψ' φ‖ ≤ 2 * ‖δ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
    rw [hT x, norm_smul]
    have horth2 : inner ℂ (inner ℂ δ x • t) (inner ℂ t x • δ) = 0 := by
      rw [inner_smul_left, inner_smul_right, htδ]
      simp
    have hpy : ‖inner ℂ δ x • t + inner ℂ t x • δ‖ ^ 2 =
        ‖inner ℂ δ x • t‖ ^ 2 + ‖inner ℂ t x • δ‖ ^ 2 := by
      rw [sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
    have e1 : ‖inner ℂ δ x • t‖ ≤ ‖δ‖ * ‖x‖ * ‖t‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_inner_le_norm δ x) (norm_nonneg _)
    have e2 : ‖inner ℂ t x • δ‖ ≤ ‖t‖ * ‖x‖ * ‖δ‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_inner_le_norm t x) (norm_nonneg _)
    have hsq : ‖inner ℂ δ x • t + inner ℂ t x • δ‖ ^ 2 ≤ (4 * ‖δ‖ * ‖x‖) ^ 2 := by
      rw [hpy]
      set D : ℝ := (‖δ‖ * ‖x‖) ^ 2 with hD
      have a1 : ‖inner ℂ δ x • t‖ ^ 2 ≤ D * ‖t‖ ^ 2 := by
        rw [hD, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) e1 2
      have a2 : ‖inner ℂ t x • δ‖ ^ 2 ≤ D * ‖t‖ ^ 2 := by
        have e2' : ‖inner ℂ t x • δ‖ ≤ ‖δ‖ * ‖x‖ * ‖t‖ := by
          calc ‖inner ℂ t x • δ‖ ≤ ‖t‖ * ‖x‖ * ‖δ‖ := e2
            _ = ‖δ‖ * ‖x‖ * ‖t‖ := by ring
        rw [hD, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) e2' 2
      have hD0 : 0 ≤ D := sq_nonneg _
      have h8 : D * ‖t‖ ^ 2 ≤ D * 8 := mul_le_mul_of_nonneg_left ht2 hD0
      have h16 : (4 * ‖δ‖ * ‖x‖) ^ 2 = 16 * D := by rw [hD]; ring
      rw [h16]
      linarith
    have hle : ‖inner ℂ δ x • t + inner ℂ t x • δ‖ ≤ 4 * ‖δ‖ * ‖x‖ := by
      have h0 : 0 ≤ 4 * ‖δ‖ * ‖x‖ := by positivity
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
    have hhalf : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by
      rw [norm_neg, norm_div, norm_one]; norm_num
    rw [hhalf]
    linarith
  calc ‖pCF ψ φ - pCF ψ' φ‖ ≤ 2 * ‖δ‖ := hbound
    _ ≤ 2 * Real.sqrt (b / c) := by linarith [hpart1]
