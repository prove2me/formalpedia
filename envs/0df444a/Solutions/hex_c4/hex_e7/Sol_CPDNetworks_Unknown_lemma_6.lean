-- Prove2me | solution 1 for CPDNetworks.Unknown.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:32:19.084602+00:00
-- url     : https://prove2.me/submissions/751a644c-939a-4f38-b224-ed197a892572

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_17.hex_1d.Def_CPDNetworks_Unknown_Setting
import Theorems.hex_19.hex_5e.Thm_CPDNetworks_Unknown_grid_card
import Theorems.hex_a4.hex_79.Thm_CPDNetworks_Unknown_decomposition_7
import Theorems.hex_e0.hex_b0.Thm_CPDNetworks_Unknown_dyadic_mu_bound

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
    (n T : ℕ) (ω α β R : ℝ) (hn : 1 ≤ n) (hT : 2 ≤ T) (hω : 0 ≤ ω)
    (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hR : 4 * Real.sqrt 6 * (1 + ε) * Real.sqrt (ω / T) +
        Real.sqrt 3 * Cε / Real.sqrt T *
          (Real.log (4 * n * Real.logb 2 T / α) + Real.log (2 * n / β)) ≤ R) :
    CPDNetworks.Lower.typeII (n := n) (T := T) (DT T) ω R (testGrid (thrGrid ε Cε ω α n T)) ≤ β := by
  classical
  have hCpos := C_pos ε Cε hε hε2 hC
  obtain ⟨_, hsub⟩ := CPDNetworks.Unknown.grid_card T hT
  set G := dyadicGrid T with hGdef
  set H := thrGrid ε Cε ω α n T with hH
  apply Real.sSup_le _ hβ.le
  rintro p ⟨τ, hτD, Θa, Θb, Pm, hW, rfl⟩
  simp only [DT, Finset.mem_Icc] at hτD
  have hτ1 : 1 ≤ τ := hτD.1
  have hτT : τ < T := by omega
  obtain ⟨hSa, hSb, hRq⟩ := hW
  obtain ⟨⟨⟨hΘas, hΘa01⟩, hΘad⟩, ⟨⟨hPs, hP01⟩, hPd, hPpos⟩, hNa⟩ := hSa
  obtain ⟨⟨⟨hΘbs, hΘb01⟩, hΘbd⟩, _, hNb⟩ := hSb
  set B : Fin T → Matrix (Fin n) (Fin n) ℝ := altParam τ Θa Θb Pm with hBdef
  have hBcases : ∀ s, B s = Pm ⊙ Θb ∨ B s = Pm ⊙ Θa := by
    intro s; simp only [hBdef, altParam]; split_ifs <;> simp
  have h01 : ∀ Θ : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ Θ i j ∧ Θ i j ≤ 1) →
      ∀ i j, 0 ≤ (Pm ⊙ Θ) i j ∧ (Pm ⊙ Θ) i j ≤ 1 := by
    intro Θ hΘ i j
    simp only [Matrix.hadamard_apply]
    obtain ⟨a0, a1⟩ := hP01 i j
    obtain ⟨b0, b1⟩ := hΘ i j
    exact ⟨mul_nonneg a0 b0, by nlinarith⟩
  have hB01 : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1 := by
    intro t i j
    rcases hBcases t with h | h <;> rw [h]
    · exact h01 Θb hΘb01 i j
    · exact h01 Θa hΘa01 i j
  have hC0 : ∀ Θ : Matrix (Fin n) (Fin n) ℝ, Θ.IsSymm → (∀ i j, 0 ≤ Θ i j ∧ Θ i j ≤ 1) →
      (∀ i, Θ i i = 0) → IsConnProb0 (Pm ⊙ Θ) := by
    intro Θ hs h01' hd
    refine ⟨⟨?_, h01 Θ h01'⟩, fun i => by simp [hd i]⟩
    ext i j
    simp only [Matrix.transpose_apply, Matrix.hadamard_apply]
    rw [← Matrix.transpose_apply Pm, ← Matrix.transpose_apply Θ, hPs.eq, hs.eq]
  have hB0 : ∀ s, IsConnProb0 (B s) := by
    intro s
    rcases hBcases s with h | h <;> rw [h]
    · exact hC0 Θb hΘbs hΘb01 hΘbd
    · exact hC0 Θa hΘas hΘa01 hΘad
  have hBN : ∀ s, norm1inf (B s) ≤ ω := by
    intro s; rcases hBcases s with h | h <;> rw [h] <;> assumption
  -- the grid point capturing the signal
  obtain ⟨t, htG, hmu⟩ := CPDNetworks.Unknown.dyadic_mu_bound T τ hτ1 hτT
  have htD := hsub htG
  simp only [DT, Finset.mem_Icc] at htD
  have ht1 : 1 ≤ t := htD.1
  have htT : t < T := by omega
  obtain ⟨hdec, _, _⟩ := CPDNetworks.Unknown.decomposition_7 n T τ Θa Θb Pm hτ1 hτT
  set D := Pm ⊙ (Θa - Θb) with hD
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hq0 : 0 ≤ q ((τ : ℝ) / T) := Real.sqrt_nonneg _
  have hc0 : 0 ≤ 1 / Real.sqrt 3 * Real.sqrt T := by positivity
  have hmu0 : 0 ≤ CPDNetworks.Known.mu T τ t :=
    le_trans (mul_nonneg hc0 hq0) hmu
  -- the signal is at least 4√2(1+ε)√ω + Cε(Lα + Lβ)
  set Lα := Real.log (4 * n * Real.logb 2 T / α) with hLα
  set Lβ := Real.log (2 * n / β) with hLβ
  have hsig : 4 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω + Cε * (Lα + Lβ) ≤
      CPDNetworks.Known.mu T τ t * matrixOpNorm D := by
    have h1 : 1 / Real.sqrt 3 * Real.sqrt T * (4 * Real.sqrt 6 * (1 + ε) * Real.sqrt (ω / T) +
        Real.sqrt 3 * Cε / Real.sqrt T * (Lα + Lβ)) =
        4 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω + Cε * (Lα + Lβ) := by
      have e1 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have e2 : Real.sqrt (ω / T) = Real.sqrt ω / Real.sqrt T := Real.sqrt_div' ω hT0.le
      have h3 : 0 < Real.sqrt 3 := by positivity
      have hTs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
      rw [e1, e2]
      field_simp
    calc 4 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω + Cε * (Lα + Lβ)
        ≤ 1 / Real.sqrt 3 * Real.sqrt T * R := by
          rw [← h1]; exact mul_le_mul_of_nonneg_left hR hc0
      _ ≤ 1 / Real.sqrt 3 * Real.sqrt T * (q ((τ : ℝ) / T) * matrixOpNorm D) :=
          mul_le_mul_of_nonneg_left hRq hc0
      _ = 1 / Real.sqrt 3 * Real.sqrt T * q ((τ : ℝ) / T) * matrixOpNorm D := by ring
      _ ≤ CPDNetworks.Known.mu T τ t * matrixOpNorm D :=
          mul_le_mul_of_nonneg_right hmu (opN_nonneg D)
  -- on acceptance, the noise is large
  have hacc : ∀ y, testGrid (n := n) (T := T) H y = false →
      2 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω + Cε * Lβ ≤
        matrixOpNorm (CPDNetworks.Known.noise B y t) := by
    intro y hy
    have hle : matrixOpNorm (cusum y t) ≤ H := by
      simp only [testGrid, decide_eq_false_iff_not, not_exists, not_and, not_lt] at hy
      exact hy t htG
    rw [hdec y t ht1 htT] at hle
    have htri := opN_add (-(CPDNetworks.Known.mu T τ t) • D) (CPDNetworks.Known.noise B y t)
    have hneg := opN_add ((-(CPDNetworks.Known.mu T τ t) • D) + CPDNetworks.Known.noise B y t)
      (-(CPDNetworks.Known.noise B y t))
    rw [add_neg_cancel_right, opN_smul, opN_neg, abs_neg, abs_of_nonneg hmu0] at hneg
    simp only [hH, thrGrid] at hle
    rw [← hLα] at hle
    nlinarith
  -- conclude
  by_contra hcon
  push Not at hcon
  set c := min (prob B (fun y => testGrid (n := n) (T := T) H y = false)) 1 with hc
  have hβc : β < c := lt_min hcon hβ1
  set δ := (β + c) / 2 with hδ
  have hδβ : β < δ := by rw [hδ]; linarith
  have hδc : δ < c := by rw [hδ]; linarith
  have hδ1 : δ < 1 := lt_of_lt_of_le hδc (min_le_right _ _)
  have hδp : δ < prob B (fun y => testGrid (n := n) (T := T) H y = false) :=
    lt_of_lt_of_le hδc (min_le_left _ _)
  have hδ0 : 0 < δ := by linarith
  have hnc := hC n T t B δ hB0 ht1 htT hδ0 hδ1
  set E : Obs n T → Prop := fun y => matrixOpNorm (CPDNetworks.Known.noise B y t) ≤
      2 * Real.sqrt 2 * (1 + ε) * Real.sqrt (t * ((T : ℝ) - t) / T) *
        Real.sqrt (((t : ℝ)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
          (((T : ℝ) - t)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s)) +
        Cε * Real.log (2 * n / δ) with hE
  have hbnd : 2 * Real.sqrt 2 * (1 + ε) * Real.sqrt (t * ((T : ℝ) - t) / T) *
        Real.sqrt (((t : ℝ)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
          (((T : ℝ) - t)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s)) +
        Cε * Real.log (2 * n / δ) < 2 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω + Cε * Lβ := by
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have htT' : (t : ℝ) < T := by exact_mod_cast htT
    have hTt : (0 : ℝ) < T - t := by linarith
    have hs1 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) ≤ t * ω := by
      calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), ω :=
            Finset.sum_le_sum fun s _ => hBN s
        _ = t * ω := by rw [Finset.sum_const, nsmul_eq_mul, card_lt T t htT.le]
    have hs2 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s) ≤
        (T - t) * ω := by
      calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), ω :=
            Finset.sum_le_sum fun s _ => hBN s
        _ = (T - t) * ω := by rw [Finset.sum_const, nsmul_eq_mul, card_ge T t htT.le]
    have hsq : Real.sqrt (t * ((T : ℝ) - t) / T) *
        Real.sqrt (((t : ℝ)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
          (((T : ℝ) - t)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s)) ≤
        Real.sqrt ω := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      calc t * ((T : ℝ) - t) / T * (((t : ℝ)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
          (((T : ℝ) - t)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s))
          ≤ t * ((T : ℝ) - t) / T * (((t : ℝ)⁻¹) ^ 2 * (t * ω) +
              (((T : ℝ) - t)⁻¹) ^ 2 * ((T - t) * ω)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
              (mul_le_mul_of_nonneg_left hs2 (by positivity))
        _ = ω := by field_simp; ring
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog : Real.log (2 * n / δ) < Lβ := by
      rw [hLβ]
      apply Real.log_lt_log (by positivity)
      exact div_lt_div_of_pos_left (by positivity) hβ hδβ
    have hk : 0 ≤ 2 * Real.sqrt 2 * (1 + ε) := by positivity
    have := mul_le_mul_of_nonneg_left hsq hk
    have := mul_lt_mul_of_pos_left hlog hCpos
    nlinarith
  have hsub' : prob B (fun y => testGrid (n := n) (T := T) H y = false) ≤
      prob B (fun y => ¬ E y) := by
    apply prob_mono B hB01
    intro y hy hEy
    have := hacc y hy
    simp only [hE] at hEy
    linarith
  have := prob_add_compl B E
  linarith
