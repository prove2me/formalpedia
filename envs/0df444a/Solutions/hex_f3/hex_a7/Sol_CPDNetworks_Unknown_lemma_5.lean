-- Prove2me | solution 1 for CPDNetworks.Unknown.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:29:37.057023+00:00
-- url     : https://prove2.me/submissions/5d0aa4c5-00ba-4ca7-9db2-9184af8df5be

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_17.hex_1d.Def_CPDNetworks_Unknown_Setting
import Theorems.hex_19.hex_5e.Thm_CPDNetworks_Unknown_grid_card

open scoped Matrix
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.Aux56
open CPDNetworks.Lower

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

lemma weight_nonneg {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (y : Obs n T) : 0 ≤ weight B y := by
  unfold weight
  exact Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun p _ =>
    bern_nonneg (hB _ _ _).1 (hB _ _ _).2 _

lemma sum_weight {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    ∑ y : Obs n T, weight B y = 1 := by
  unfold weight
  have h1 : ∀ t : Fin T, ∑ z : Pair n → Bool, ∏ p : Pair n, bern (B t p.1.1 p.1.2) (z p) = 1 := by
    intro t
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    apply Finset.prod_eq_one
    intro p _
    simp [bern]
  have h2 := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Pair n → Bool)))
    (fun t z => ∏ p : Pair n, bern (B t p.1.1 p.1.2) (z p))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  exact Finset.prod_eq_one fun t _ => h1 t

lemma prob_add_compl {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (E : Obs n T → Prop) :
    prob B E + prob B (fun y => ¬ E y) = 1 := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib, ← sum_weight B]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : E y <;> simp [h]

lemma prob_mono {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (E F : Obs n T → Prop) (h : ∀ y, E y → F y) :
    prob B E ≤ prob B F := by
  classical
  unfold prob
  apply Finset.sum_le_sum
  intro y _
  have := weight_nonneg B hB y
  by_cases hE : E y
  · simp [hE, h y hE]
  · by_cases hF : F y <;> simp [hE, hF, this]

lemma prob_nonneg {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (E : Obs n T → Prop) : 0 ≤ prob B E := by
  classical
  unfold prob
  apply Finset.sum_nonneg
  intro y _
  have := weight_nonneg B hB y
  split_ifs <;> simp [this]

lemma prob_exists_le {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) {ι : Type*} (S : Finset ι)
    (E : ι → Obs n T → Prop) :
    prob B (fun y => ∃ t ∈ S, E t y) ≤ ∑ t ∈ S, prob B (E t) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  have hw := weight_nonneg B hB y
  by_cases h : ∃ t ∈ S, E t y
  · obtain ⟨t, htS, ht⟩ := h
    simp only [show (∃ t ∈ S, E t y) from ⟨t, htS, ht⟩, if_true]
    calc weight B y = (if E t y then weight B y else 0) := by simp [ht]
      _ ≤ ∑ i ∈ S, (if E i y then weight B y else 0) :=
          Finset.single_le_sum (f := fun i => if E i y then weight B y else 0)
            (fun i _ => by split_ifs <;> simp [hw]) htS
  · simp only [h, if_false]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw]


lemma weight_le_prob {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (E : Obs n T → Prop) (y : Obs n T) (hy : E y) :
    weight B y ≤ prob B E := by
  classical
  calc weight B y = ∑ y', if y' = y then weight B y' else 0 := by simp
    _ ≤ prob B E := by
      unfold prob
      apply Finset.sum_le_sum
      intro y' _
      have := weight_nonneg B hB y'
      by_cases h : y' = y
      · subst h; simp [hy]
      · by_cases h2 : E y' <;> simp [h, h2, this]

/-! Operator norm facts. -/

lemma opN_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B := by
  unfold matrixOpNorm
  rw [map_add, map_add]
  exact norm_add_le _ _

lemma opN_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (c • A) = |c| * matrixOpNorm A := by
  unfold matrixOpNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

lemma opN_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (-A) = matrixOpNorm A := by
  unfold matrixOpNorm
  rw [map_neg, map_neg, norm_neg]

lemma opN_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matrixOpNorm A := by
  unfold matrixOpNorm; exact norm_nonneg _

lemma abs_entry_le_opN {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ matrixOpNorm A := by
  unfold matrixOpNorm
  set L := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hv : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  have h1 : ‖L (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖L‖ := by
    simpa [hv] using L.le_opNorm (EuclideanSpace.single j (1 : ℝ))
  have h2 : (L (EuclideanSpace.single j (1 : ℝ))) i = A i j := by
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have h3 : |(L (EuclideanSpace.single j (1 : ℝ))) i| ≤ ‖L (EuclideanSpace.single j (1 : ℝ))‖ := by
    have := PiLp.norm_apply_le (L (EuclideanSpace.single j (1 : ℝ))) i
    simpa [Real.norm_eq_abs] using this
  rw [← h2]; linarith

/-! The CUSUM of a constant-parameter law is its noise. -/

lemma card_lt (T t : ℕ) (htT : t ≤ T) :
    ((Finset.univ.filter (fun s : Fin T => (s : ℕ) < t)).card : ℝ) = t := by
  rw [Fin.card_filter_val_lt]; simp [htT]

lemma card_ge (T t : ℕ) (htT : t ≤ T) :
    ((Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ))).card : ℝ) = T - t := by
  have : (Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ))) =
      (Finset.univ.filter (fun s : Fin T => (s : ℕ) < t))ᶜ := by
    ext s; simp
  rw [this, Finset.card_compl, Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right htT,
    Nat.cast_sub htT]

lemma cusum_eq_noise_const {n T : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : Obs n T) (t : ℕ)
    (ht1 : 1 ≤ t) (htT : t < T) :
    cusum y t = Known.noise (fun _ => M) y t := by
  unfold cusum Known.noise
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, card_lt T t htT.le,
    card_ge T t htT.le]
  have h1 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have h2 : (T : ℝ) - t ≠ 0 := by
    have : (t : ℝ) < T := by exact_mod_cast htT
    linarith
  rw [smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul]
  abel

lemma C_pos (ε C : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hC : Known.IsNoiseConst ε C) : 0 < C := by
  classical
  by_contra hle
  push Not at hle
  set b : ℝ := 1 / 100 with hb
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 0 else b with hM
  set B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => M with hBdef
  set δ : ℝ := b * (1 - b) with hδ
  have hB01 : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1 := by
    intro t i j; simp only [hBdef, hM, Matrix.of_apply]; split_ifs <;> norm_num [hb]
  have hB0 : ∀ s, IsConnProb0 (B s) := by
    intro s
    refine ⟨⟨?_, fun i j => hB01 s i j⟩, fun i => by simp [hBdef, hM]⟩
    ext i j; simp only [hBdef, hM, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hδ0 : 0 < δ := by norm_num [hδ, hb]
  have hδ1 : δ < 1 := by norm_num [hδ, hb]
  have h := hC 2 2 1 B δ hB0 le_rfl (by norm_num) hδ0 hδ1
  set E : Obs 2 2 → Prop := fun y => matrixOpNorm (Known.noise B y 1) ≤
        2 * Real.sqrt 2 * (1 + ε) * Real.sqrt ((1:ℕ) * (((2:ℕ) : ℝ) - (1:ℕ)) / (2:ℕ)) *
          Real.sqrt ((((1:ℕ) : ℝ)⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => (s : ℕ) < 1), norm1inf (B s) +
            ((((2:ℕ) : ℝ) - (1:ℕ))⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => 1 ≤ (s : ℕ)), norm1inf (B s)) +
          C * Real.log (2 * (2:ℕ) / δ) with hE
  -- norm1inf M = b
  have hN : norm1inf M = b := by
    unfold norm1inf
    have : ∀ j : Fin 2, ∑ i, |M i j| = b := by
      intro j; fin_cases j <;> simp [hM, Fin.sum_univ_two, hb]
    simp only [this, ciSup_const]
  set y0 : Obs 2 2 := fun s _ => decide (s = 0) with hy0
  -- the bound is small
  have hbnd : 2 * Real.sqrt 2 * (1 + ε) * Real.sqrt ((1:ℕ) * (((2:ℕ) : ℝ) - (1:ℕ)) / (2:ℕ)) *
          Real.sqrt ((((1:ℕ) : ℝ)⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => (s : ℕ) < 1), norm1inf (B s) +
            ((((2:ℕ) : ℝ) - (1:ℕ))⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => 1 ≤ (s : ℕ)), norm1inf (B s)) +
          C * Real.log (2 * (2:ℕ) / δ) < Real.sqrt 2 / 2 := by
    have hs1 : ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => (s : ℕ) < 1), norm1inf (B s) = b := by
      have : Finset.univ.filter (fun s : Fin 2 => (s : ℕ) < 1) = {0} := by decide
      rw [this]; simp [hBdef, hN]
    have hs2 : ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => 1 ≤ (s : ℕ)), norm1inf (B s) = b := by
      have : Finset.univ.filter (fun s : Fin 2 => 1 ≤ (s : ℕ)) = {1} := by decide
      rw [this]; simp [hBdef, hN]
    rw [hs1, hs2]
    have hsq : Real.sqrt ((1:ℕ) * (((2:ℕ) : ℝ) - (1:ℕ)) / (2:ℕ)) *
        Real.sqrt ((((1:ℕ) : ℝ)⁻¹) ^ 2 * b + ((((2:ℕ) : ℝ) - (1:ℕ))⁻¹) ^ 2 * b) = 1 / 10 := by
      rw [← Real.sqrt_mul (by norm_num)]
      rw [show ((1:ℕ) * (((2:ℕ) : ℝ) - (1:ℕ)) / (2:ℕ)) *
          ((((1:ℕ) : ℝ)⁻¹) ^ 2 * b + ((((2:ℕ) : ℝ) - (1:ℕ))⁻¹) ^ 2 * b) = (1/10)^2 by
            norm_num [hb]]
      exact Real.sqrt_sq (by norm_num)
    have hlog : 0 ≤ Real.log (2 * (2:ℕ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ0]; norm_num [hδ, hb]
    have hCl : C * Real.log (2 * (2:ℕ) / δ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hlog
    have hs2pos : 0 < Real.sqrt 2 := by positivity
    calc 2 * Real.sqrt 2 * (1 + ε) * Real.sqrt ((1:ℕ) * (((2:ℕ) : ℝ) - (1:ℕ)) / (2:ℕ)) *
          Real.sqrt ((((1:ℕ) : ℝ)⁻¹) ^ 2 * b + ((((2:ℕ) : ℝ) - (1:ℕ))⁻¹) ^ 2 * b) +
          C * Real.log (2 * (2:ℕ) / δ)
        = 2 * Real.sqrt 2 * (1 + ε) * (1 / 10) + C * Real.log (2 * (2:ℕ) / δ) := by
          rw [mul_assoc (2 * Real.sqrt 2 * (1 + ε)), hsq]
      _ < Real.sqrt 2 / 2 := by nlinarith
  -- the noise at y0 is large
  have hbig : Real.sqrt 2 / 2 ≤ matrixOpNorm (Known.noise B y0 1) := by
    have := abs_entry_le_opN (Known.noise B y0 1) 0 1
    have hentry : Known.noise B y0 1 0 1 = Real.sqrt 2 / 2 := by
      have hf1 : Finset.univ.filter (fun s : Fin 2 => (s : ℕ) < 1) = {0} := by decide
      have hf2 : Finset.univ.filter (fun s : Fin 2 => 1 ≤ (s : ℕ)) = {1} := by decide
      unfold Known.noise
      rw [hf1, hf2]
      simp [obsMat, hy0, hBdef, hM, Matrix.smul_apply]
      have h2 : (2:ℝ) - 1 = 1 := by norm_num
      rw [h2]
      field_simp
      simp
    rw [hentry] at this
    rw [abs_of_pos (by positivity)] at this
    exact this
  have hbad : ¬ E y0 := by
    simp only [hE]; intro h'; linarith
  have hw : weight B y0 = δ := by
    unfold weight
    have hp : ∀ t : Fin 2, ∏ p : Pair 2, bern (B t p.1.1 p.1.2) (y0 t p) = bern b (decide (t = 0)) := by
      intro t
      have : ∀ p : Pair 2, bern (B t p.1.1 p.1.2) (y0 t p) = bern b (decide (t = 0)) := by
        intro p
        have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
        simp [hBdef, hM, hne, hy0]
      rw [Finset.prod_congr rfl (fun p _ => this p), Finset.prod_const, Finset.card_univ,
        show Fintype.card (Pair 2) = 1 by decide, pow_one]
    rw [Finset.prod_congr rfl (fun t _ => hp t), Fin.prod_univ_two]
    simp [bern, hδ]
  have hlow : δ ≤ prob B (fun y => ¬ E y) := by
    rw [← hw]; exact weight_le_prob B hB01 _ y0 hbad
  have := prob_add_compl B E
  linarith

end CPDNetworks.Unknown.Aux56


open scoped Matrix
open HighDimProb.RandomMatrices

open CPDNetworks.Lower CPDNetworks.Unknown CPDNetworks.Unknown.Aux56 in
theorem solution (ε Cε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hC : CPDNetworks.Known.IsNoiseConst ε Cε)
    (n T : ℕ) (ω α : ℝ) (hn : 1 ≤ n) (hT : 2 ≤ T) (hω : 0 ≤ ω)
    (hα : 0 < α) (hα1 : α < 1) :
    CPDNetworks.Lower.typeI (n := n) (T := T) ω (testGrid (thrGrid ε Cε ω α n T)) ≤ α := by
  classical
  have hCpos := C_pos ε Cε hε hε2 hC
  obtain ⟨hcard, hsub⟩ := CPDNetworks.Unknown.grid_card T hT
  set G := dyadicGrid T with hGdef
  have h1G : 1 ∈ G := by
    simp only [hGdef, dyadicGrid]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0, by simp, by simp⟩
  have hGc : (1 : ℝ) ≤ G.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1G⟩
  set H := thrGrid ε Cε ω α n T with hH
  apply Real.sSup_le _ hα.le
  rintro p ⟨Θ, Pm, hS, rfl⟩
  obtain ⟨⟨⟨hΘs, hΘ01⟩, hΘd⟩, ⟨⟨hPs, hP01⟩, hPd, hPpos⟩, hN⟩ := hS
  set M := Pm ⊙ Θ with hMdef
  set B : Fin T → Matrix (Fin n) (Fin n) ℝ := nullParam Θ Pm with hBdef
  have hBM : ∀ s, B s = M := fun s => rfl
  have hB01 : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1 := by
    intro t i j
    rw [hBM]
    simp only [hMdef, Matrix.hadamard_apply]
    obtain ⟨a0, a1⟩ := hP01 i j
    obtain ⟨b0, b1⟩ := hΘ01 i j
    exact ⟨mul_nonneg a0 b0, by nlinarith⟩
  have hB0 : ∀ s, IsConnProb0 (B s) := by
    intro s
    rw [hBM]
    refine ⟨⟨?_, fun i j => by simpa [hBM] using hB01 s i j⟩, fun i => by simp [hMdef, hΘd i]⟩
    ext i j
    simp only [hMdef, Matrix.transpose_apply, Matrix.hadamard_apply]
    rw [← Matrix.transpose_apply Pm, ← Matrix.transpose_apply Θ, hPs.eq, hΘs.eq]
  have hN0 : 0 ≤ norm1inf M := by
    unfold norm1inf
    exact Real.iSup_nonneg fun j => Finset.sum_nonneg fun i _ => abs_nonneg _
  set δ := α / G.card with hδ
  have hδ0 : 0 < δ := div_pos hα (by linarith)
  have hδα : δ ≤ α := div_le_self hα.le hGc
  have hδ1 : δ < 1 := lt_of_le_of_lt hδα hα1
  -- per grid point
  have key : ∀ t ∈ G, prob B (fun y => H < matrixOpNorm (cusum y t)) ≤ δ := by
    intro t ht
    have htD := hsub ht
    simp only [DT, Finset.mem_Icc] at htD
    have ht1 : 1 ≤ t := htD.1
    have htT : t < T := by omega
    have hnc := hC n T t B δ hB0 ht1 htT hδ0 hδ1
    set E : Obs n T → Prop := fun y => matrixOpNorm (CPDNetworks.Known.noise B y t) ≤
        2 * Real.sqrt 2 * (1 + ε) * Real.sqrt (t * ((T : ℝ) - t) / T) *
          Real.sqrt (((t : ℝ)⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
            (((T : ℝ) - t)⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s)) +
          Cε * Real.log (2 * n / δ) with hE
    -- the bound is at most H
    have hbnd : 2 * Real.sqrt 2 * (1 + ε) * Real.sqrt (t * ((T : ℝ) - t) / T) *
          Real.sqrt (((t : ℝ)⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
            (((T : ℝ) - t)⁻¹) ^ 2 *
              ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s)) +
          Cε * Real.log (2 * n / δ) ≤ H := by
      simp only [hBM, Finset.sum_const, nsmul_eq_mul, card_lt T t htT.le, card_ge T t htT.le]
      have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have htT' : (t : ℝ) < T := by exact_mod_cast htT
      have hT0 : (0 : ℝ) < T := by linarith
      have hTt : (0 : ℝ) < T - t := by linarith
      have hsq : Real.sqrt (t * ((T : ℝ) - t) / T) *
          Real.sqrt (((t : ℝ)⁻¹) ^ 2 * (t * norm1inf M) +
            (((T : ℝ) - t)⁻¹) ^ 2 * ((T - t) * norm1inf M)) = Real.sqrt (norm1inf M) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
        ring
      rw [mul_assoc (2 * Real.sqrt 2 * (1 + ε)), hsq]
      simp only [hH, thrGrid]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hlogb : (G.card : ℝ) ≤ 2 * Real.logb 2 T := hcard
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (by positivity)
      · apply mul_le_mul_of_nonneg_left _ hCpos.le
        apply Real.log_le_log (by positivity)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hα.le
        nlinarith
    have hsub' : prob B (fun y => H < matrixOpNorm (cusum y t)) ≤ prob B (fun y => ¬ E y) := by
      apply prob_mono B hB01
      intro y hy hEy
      rw [cusum_eq_noise_const M y t ht1 htT] at hy
      simp only [hE] at hEy
      have : (fun _ : Fin T => M) = B := rfl
      rw [this] at hy
      linarith
    have := prob_add_compl B E
    linarith
  have hev : (fun y => testGrid (n := n) (T := T) H y = true) =
      (fun y => ∃ t ∈ G, H < matrixOpNorm (cusum y t)) := by
    funext y
    simp [testGrid, hGdef]
  rw [hev]
  calc prob B (fun y => ∃ t ∈ G, H < matrixOpNorm (cusum y t))
      ≤ ∑ t ∈ G, prob B (fun y => H < matrixOpNorm (cusum y t)) := prob_exists_le B hB01 G _
    _ ≤ ∑ t ∈ G, δ := Finset.sum_le_sum key
    _ = α := by
      rw [Finset.sum_const, nsmul_eq_mul, hδ]
      field_simp
