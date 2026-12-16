-- Prove2me | solution 1 for Lyu2026GHZDepth.thm2_only_if
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T16:43:07.596741+00:00
-- url     : https://prove2.me/submissions/43324e8f-d63d-47d1-80bc-ceab038c7ab9

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

open Finset Lyu2026GHZDepth

namespace LGHZ26OnlyIf

open Classical

variable {N : ℕ}

lemma restrict_const {π : QPartition N} {z : Str N} (hz : BlockConst π z)
    {B : Finset (Fin N)} (hB : B ∈ π.parts) (hne : B.Nonempty) :
    (fun i : B => z i) = fun _ => z hne.choose := by
  funext i
  exact hz B hB i i.2 hne.choose hne.choose_spec

/-- For a product vector with all block amplitudes at `0_B` and `1_B` nonzero, the logarithmic
tilt `s_B = log |φ_B(0_B)| - log |φ_B(1_B)|` turns `|ψ(0)| |ψ(1)| μ(z)` into `|ψ(z)|²` on
block-constant strings. -/
lemma prod_tilt_eq {π : QPartition N} {ψ : Vec N}
    (φ : (B : Finset (Fin N)) → (B → Bool) → ℂ)
    (hφ : ∀ z : Str N, ψ z = ∏ B ∈ π.parts, φ B (fun i => z i))
    (hne0 : ∀ B ∈ π.parts, φ B (fun _ => false) ≠ 0)
    (hne1 : ∀ B ∈ π.parts, φ B (fun _ => true) ≠ 0)
    {z : Str N} (hz : BlockConst π z) :
    ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ *
        Real.exp (∑ B ∈ π.parts, (Real.log ‖φ B (fun _ => false)‖ -
          Real.log ‖φ B (fun _ => true)‖) * blockSign z B) = ‖ψ z‖ ^ 2 := by
  simp only [hφ, norm_prod, Real.exp_sum, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl (fun B hB => ?_)
  have hne : B.Nonempty := π.nonempty_of_mem_parts hB
  rw [restrict_const hz hB hne]
  have ha := norm_pos_iff.2 (hne0 B hB)
  have hb := norm_pos_iff.2 (hne1 B hB)
  have h0 : (fun i : B => zeroStr N i) = fun _ => false := rfl
  have h1 : (fun i : B => oneStr N i) = fun _ => true := rfl
  rw [h0, h1]
  simp only [blockSign, dif_pos hne]
  cases hc : z hne.choose
  · simp only [Bool.false_eq_true, if_false, mul_one]
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    field_simp
  · simp only [if_true, mul_neg, mul_one]
    rw [Real.exp_neg, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    field_simp

lemma single {π : QPartition N} {ψ : Vec N} (hψ : IsProductOver π ψ) :
    ∃ t : Finset (Fin N) → ℝ, ∀ z,
      ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ * muTilt π t z ≤ ‖ψ z‖ ^ 2 := by
  obtain ⟨φ, hφ⟩ := hψ
  by_cases h : ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ = 0
  · exact ⟨0, fun z => by rw [h, zero_mul]; positivity⟩
  · have h0 : ψ (zeroStr N) ≠ 0 := by
      intro h0; apply h; rw [h0, norm_zero, zero_mul]
    have h1 : ψ (oneStr N) ≠ 0 := by
      intro h1; apply h; rw [h1, norm_zero, mul_zero]
    have hne0 : ∀ B ∈ π.parts, φ B (fun _ => false) ≠ 0 := by
      rw [hφ] at h0
      exact fun B hB => (prod_ne_zero_iff.1 h0) B hB
    have hne1 : ∀ B ∈ π.parts, φ B (fun _ => true) ≠ 0 := by
      rw [hφ] at h1
      exact fun B hB => (prod_ne_zero_iff.1 h1) B hB
    refine ⟨fun B => Real.log ‖φ B (fun _ => false)‖ - Real.log ‖φ B (fun _ => true)‖,
      fun z => ?_⟩
    unfold muTilt
    split_ifs with hz
    · exact le_of_eq (prod_tilt_eq φ hφ hne0 hne1 hz)
    · rw [mul_zero]; positivity

/-- Jensen's inequality for `exp` merges several tilts on the same partition into one. -/
lemma jensen_tilt {ι : Type*} (P : QPartition N) (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j) (t : ι → Finset (Fin N) → ℝ) (z : Str N) :
    (∑ j ∈ J, a j) * muTilt P (fun B => if (∑ j ∈ J, a j) = 0 then 0
        else ∑ j ∈ J, (a j / ∑ j ∈ J, a j) * t j B) z ≤
      ∑ j ∈ J, a j * muTilt P (t j) z := by
  set C := ∑ j ∈ J, a j with hC
  have hC0 : 0 ≤ C := sum_nonneg ha
  unfold muTilt
  by_cases hz : BlockConst P z
  · simp only [if_pos hz]
    by_cases hCz : C = 0
    · rw [hCz, zero_mul]
      exact sum_nonneg fun j hj => mul_nonneg (ha j hj) (Real.exp_pos _).le
    · simp only [hCz, if_false]
      set x : ι → ℝ := fun j => ∑ B ∈ P.parts, t j B * blockSign z B with hx
      have hre : ∑ B ∈ P.parts, (∑ j ∈ J, a j / C * t j B) * blockSign z B =
          ∑ j ∈ J, (a j / C) * x j := by
        simp only [hx, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun B _ => by ring
      rw [hre]
      have hw0 : ∀ j ∈ J, 0 ≤ a j / C := fun j hj => div_nonneg (ha j hj) hC0
      have hw1 : ∑ j ∈ J, a j / C = 1 := by rw [← sum_div, ← hC, div_self hCz]
      have hj := convexOn_exp.map_sum_le hw0 hw1 (fun j _ => Set.mem_univ (x j))
      simp only [smul_eq_mul] at hj
      calc C * Real.exp (∑ j ∈ J, a j / C * x j)
          ≤ C * ∑ j ∈ J, a j / C * Real.exp (x j) := mul_le_mul_of_nonneg_left hj hC0
        _ = ∑ j ∈ J, a j * Real.exp (x j) := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => by field_simp
  · simp only [if_neg hz, mul_zero, sum_const_zero, le_refl]

lemma isKPartition_of {k : ℕ} (hkN : k < N) {π : QPartition N}
    (hk : ∀ B ∈ π.parts, B.card ≤ k) : IsKPartition k π := by
  refine ⟨?_, hk⟩
  have hsum : ∑ B ∈ π.parts, B.card = N := by
    rw [π.sum_card_parts, card_univ, Fintype.card_fin]
  have hle : ∑ B ∈ π.parts, B.card ≤ π.parts.card * k := by
    calc ∑ B ∈ π.parts, B.card ≤ ∑ _B ∈ π.parts, k := sum_le_sum hk
      _ = π.parts.card * k := by rw [sum_const, smul_eq_mul]
  by_contra hc
  push Not at hc
  have : π.parts.card * k ≤ 1 * k := Nat.mul_le_mul_right k (by omega)
  omega

theorem main {k : ℕ} (hkN : k < N) {σ : Op N} (hσ : IsKProducible k σ) :
    ∃ (c : QPartition N → ℝ) (s : QPartition N → Finset (Fin N) → ℝ),
      (∀ π, 0 ≤ c π) ∧
      ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖ ∧
      ∀ z : Str N,
        ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re := by
  obtain ⟨n, w, ψ, π, hw0, -, -, hk, hprod, rfl⟩ := hσ
  choose t ht using fun j => single (hprod j)
  set a : Fin n → ℝ := fun j => w j * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => mul_nonneg (hw0 j) (by positivity)
  set C : QPartition N → ℝ := fun P => ∑ j ∈ univ.filter (fun j => π j = P), a j with hC
  set S : QPartition N → Finset (Fin N) → ℝ := fun P B =>
    if C P = 0 then 0 else ∑ j ∈ univ.filter (fun j => π j = P), (a j / C P) * t j B with hS
  have hkp : ∀ j, IsKPartition k (π j) := fun j => isKPartition_of hkN (hk j)
  have hmaps : ∀ j ∈ (univ : Finset (Fin n)),
      π j ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P) :=
    fun j _ => mem_filter.2 ⟨mem_univ _, hkp j⟩
  have hentry : ∀ u v, (∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j)) u v =
      ∑ j, ((w j : ℝ) : ℂ) * (ψ j u * star (ψ j v)) := by
    intro u v
    simp [Matrix.sum_apply, pureOp]
  have hdiag : ∀ z, ((∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j)) z z).re =
      ∑ j, w j * ‖ψ j z‖ ^ 2 := by
    intro z
    rw [hentry, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hoff : ‖(∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j)) (zeroStr N) (oneStr N)‖ ≤ ∑ j, a j := by
    rw [hentry]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hw0 j)]
  have hsumC : ∑ P ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P), C P =
      ∑ j, a j := by
    simp only [hC]
    exact sum_fiberwise_of_maps_to hmaps a
  have hagg : ∀ z, ∑ P ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P),
      C P * muTilt P (S P) z ≤ ∑ j, w j * ‖ψ j z‖ ^ 2 := by
    intro z
    calc _ ≤ ∑ P ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P),
          ∑ j ∈ univ.filter (fun j => π j = P), a j * muTilt (π j) (t j) z := by
          refine sum_le_sum fun P _ => ?_
          have := jensen_tilt P (univ.filter (fun j => π j = P)) a (fun j _ => ha0 j) t z
          refine this.trans (le_of_eq (sum_congr rfl fun j hj => ?_))
          rw [(mem_filter.1 hj).2]
      _ = ∑ j, a j * muTilt (π j) (t j) z :=
          sum_fiberwise_of_maps_to hmaps (fun j => a j * muTilt (π j) (t j) z)
      _ ≤ ∑ j, w j * ‖ψ j z‖ ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          have := mul_le_mul_of_nonneg_left (ht j z) (hw0 j)
          simp only [ha]
          linarith
  set T := ∑ j, a j with hT
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => ha0 j
  set σ := ∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j) with hσdef
  set D := ‖σ (zeroStr N) (oneStr N)‖ with hD
  set l : ℝ := if T = 0 then 0 else D / T with hl
  have hl0 : 0 ≤ l := by
    simp only [hl]; split_ifs
    · exact le_rfl
    · exact div_nonneg (norm_nonneg _) hT0
  have hl1 : l ≤ 1 := by
    simp only [hl]; split_ifs with h
    · exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne hT0 (Ne.symm h))]; exact hoff
  have hlT : l * T = D := by
    simp only [hl]; split_ifs with h
    · rw [zero_mul]
      have : D ≤ 0 := by rw [← h]; exact hoff
      exact (le_antisymm this (norm_nonneg _)).symm
    · field_simp
  have hC0 : ∀ P, 0 ≤ C P := fun P => sum_nonneg fun j _ => ha0 j
  refine ⟨fun P => l * C P, S, fun P => mul_nonneg hl0 (hC0 P), ?_, ?_⟩
  · rw [← mul_sum, hsumC, hlT]
  · intro z
    have hmu : ∀ P, 0 ≤ muTilt P (S P) z := by
      intro P; unfold muTilt; split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have hnn : 0 ≤ ∑ P ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P),
        C P * muTilt P (S P) z := sum_nonneg fun P _ => mul_nonneg (hC0 P) (hmu P)
    calc ∑ P ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P),
          l * C P * muTilt P (S P) z
        = l * ∑ P ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P),
          C P * muTilt P (S P) z := by
          rw [mul_sum]; exact sum_congr rfl fun P _ => by ring
      _ ≤ 1 * ∑ P ∈ (univ : Finset (QPartition N)).filter (fun P => IsKPartition k P),
          C P * muTilt P (S P) z := mul_le_mul_of_nonneg_right hl1 hnn
      _ ≤ (σ z z).re := by rw [one_mul, hσdef, hdiag]; exact hagg z

end LGHZ26OnlyIf

open Classical in
theorem solution {N k : ℕ} (hkN : k < N) {σ : Op N} (hσ : IsKProducible k σ) :
    ∃ (c : QPartition N → ℝ) (s : QPartition N → Finset (Fin N) → ℝ),
      (∀ π, 0 ≤ c π) ∧
      ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖ ∧
      ∀ z : Str N,
        ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re :=
  LGHZ26OnlyIf.main hkN hσ
