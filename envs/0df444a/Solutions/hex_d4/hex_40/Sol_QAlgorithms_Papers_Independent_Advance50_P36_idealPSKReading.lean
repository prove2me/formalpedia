-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P36.idealPSKReading
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T11:04:41.900461+00:00
-- url     : https://prove2.me/submissions/a8203a27-1314-4bf1-b027-5c47dffdd522

import Mathlib
import Definitions.hex_78.hex_a2.Def_QAlgorithms_Papers_Independent_Advance50_P36
import Theorems.hex_26.hex_b7.Thm_QAlgorithms_Papers_Independent_Advance50_P36_piPhaseOrthogonality
import Theorems.hex_46.hex_a9.Thm_QAlgorithms_Papers_Independent_Advance50_P36_coherentAntipodalInner

noncomputable section

namespace QAlgorithms.Papers.Independent.Advance50.P36.PSKRoot

open QAlgorithms.Papers.Independent.Frontier30.P21
open QAlgorithms.Papers.Independent.Dependency50.P39 (coherentCoefficient)

lemma quad_re {L : ℕ} (T : WordFock L →L[ℂ] WordFock L) (u v : WordFock L) (A B : ℝ) :
    (inner (𝕜 := ℂ) ((A : ℂ) • u + (B : ℂ) • v) (T ((A : ℂ) • u + (B : ℂ) • v))).re =
      A ^ 2 * (inner (𝕜 := ℂ) u (T u)).re +
        A * B * (inner (𝕜 := ℂ) u (T v) + inner (𝕜 := ℂ) v (T u)).re +
        B ^ 2 * (inner (𝕜 := ℂ) v (T v)).re := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
  ring

lemma normsq_re {L : ℕ} (x : WordFock L) : ‖x‖ ^ 2 = (inner (𝕜 := ℂ) x x).re :=
  (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

lemma norm_sq_comb {L : ℕ} (u v : WordFock L) (A B κ : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner (𝕜 := ℂ) u v = (κ : ℂ)) :
    ‖(A : ℂ) • u + (B : ℂ) • v‖ ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * κ := by
  have h := quad_re (ContinuousLinearMap.id ℂ (WordFock L)) u v A B
  simp only [ContinuousLinearMap.id_apply] at h
  rw [normsq_re, h, ← normsq_re, ← normsq_re, hu, hv, ← inner_conj_symm v u, huv]
  simp only [Complex.conj_ofReal, Complex.add_re, Complex.ofReal_re]
  ring

lemma inner_comb {L : ℕ} (u v x : WordFock L) (A B : ℝ) :
    inner (𝕜 := ℂ) ((A : ℂ) • u + (B : ℂ) • v) x =
      (A : ℂ) * inner (𝕜 := ℂ) u x + (B : ℂ) * inner (𝕜 := ℂ) v x := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]

/-- The projection effect onto a unit vector. -/
def projEffect {L : ℕ} (w : WordFock L) (hw : ‖w‖ = 1) : BinaryEffect L where
  operator := InnerProductSpace.rankOne ℂ w w
  selfAdjoint := InnerProductSpace.adjoint_rankOne w w
  nonnegative := by
    intro x
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm x w,
      Complex.mul_conj]
    simp [Complex.normSq_nonneg]
  atMostIdentity := by
    intro x
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm x w,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have := norm_inner_le_norm (𝕜 := ℂ) w x
    rw [hw, one_mul] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

lemma projEffect_re {L : ℕ} (w : WordFock L) (hw : ‖w‖ = 1) (x : WordFock L) :
    (inner (𝕜 := ℂ) x ((projEffect w hw).operator x)).re = ‖inner (𝕜 := ℂ) w x‖ ^ 2 := by
  change (inner (𝕜 := ℂ) x (InnerProductSpace.rankOne ℂ w w x)).re = _
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm x w,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma error_ge_zero {L : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : WordFock L)
    (hu : ‖u‖ = 1) (T : BinaryEffect L) : 0 ≤ binaryAverageError p u v T.operator := by
  unfold binaryAverageError
  have h1 := T.atMostIdentity u
  have h2 := T.nonnegative v
  rw [hu] at h1
  have : 0 ≤ 1 - p := by linarith
  have : 0 ≤ 1 - (inner (𝕜 := ℂ) u (T.operator u)).re := by linarith
  positivity

lemma orth_isLeast {L : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : WordFock L)
    (hu : ‖u‖ = 1) (huv : inner (𝕜 := ℂ) u v = 0) :
    IsLeast (binaryErrorValues p u v) 0 := by
  refine ⟨⟨projEffect u hu, ?_⟩, ?_⟩
  · unfold binaryAverageError
    rw [projEffect_re, projEffect_re, huv, inner_self_eq_norm_sq_to_K, hu]
    simp
  · rintro e ⟨T, rfl⟩
    exact error_ge_zero p hp0 hp1 u v hu T

lemma helstrom_scalar (p k D qu qv X : ℝ)
    (hD2 : D ^ 2 = 1 - 4 * p * (1 - p) * k ^ 2)
    (hmD : 2 * p - 1 ≤ D) (hmD' : -(2 * p - 1) ≤ D)
    (hF0 : 0 < (1 - k + D - (2 * p - 1) * k) ^ 2 + (1 - k - D + (2 * p - 1) * k) ^ 2 +
      2 * (1 - k + D - (2 * p - 1) * k) * (1 - k - D + (2 * p - 1) * k) * k)
    (hG0 : 0 < (D - (2 * p - 1) * k - 1 - k) ^ 2 + (D - (2 * p - 1) * k + 1 + k) ^ 2 +
      2 * (D - (2 * p - 1) * k - 1 - k) * (D - (2 * p - 1) * k + 1 + k) * k)
    (hf : (1 - k + D - (2 * p - 1) * k) ^ 2 * qu +
        (1 - k + D - (2 * p - 1) * k) * (1 - k - D + (2 * p - 1) * k) * X +
        (1 - k - D + (2 * p - 1) * k) ^ 2 * qv ≤
      (1 - k + D - (2 * p - 1) * k) ^ 2 + (1 - k - D + (2 * p - 1) * k) ^ 2 +
      2 * (1 - k + D - (2 * p - 1) * k) * (1 - k - D + (2 * p - 1) * k) * k)
    (hg : 0 ≤ (D - (2 * p - 1) * k - 1 - k) ^ 2 * qu +
        (D - (2 * p - 1) * k - 1 - k) * (D - (2 * p - 1) * k + 1 + k) * X +
        (D - (2 * p - 1) * k + 1 + k) ^ 2 * qv) :
    (1 - D) / 2 ≤ p * (1 - qu) + (1 - p) * qv := by
  set m := 2 * p - 1 with hm
  set A := 1 - k + D - m * k with hA
  set B := 1 - k - D + m * k with hB
  set C := D - m * k - 1 - k with hC
  set E := D - m * k + 1 + k with hE
  set F := A ^ 2 + B ^ 2 + 2 * A * B * k with hFdef
  set G := C ^ 2 + E ^ 2 + 2 * C * E * k with hGdef
  have key : 2 * F * G * (p * (1 - qu) + (1 - p) * qv - (1 - D) / 2) =
      (D + m) * G * (F - (A ^ 2 * qu + A * B * X + B ^ 2 * qv)) +
        (D - m) * F * (C ^ 2 * qu + C * E * X + E ^ 2 * qv) := by
    simp only [hFdef, hGdef, hA, hB, hC, hE, hm]
    linear_combination (-4 * (D ^ 2 - 4 * D * k * p + 2 * D * k + 4 * k ^ 2 * p ^ 2 -
      4 * k ^ 2 * p + 1) * (D * X - D * k * qu - D * k * qv - 2 * X * k * p + X * k +
      2 * k ^ 2 * p * qu + 2 * k ^ 2 * p * qv - 2 * k ^ 2 * qv - qu + qv)) * hD2
  have h1 : 0 ≤ (D + m) * G * (F - (A ^ 2 * qu + A * B * X + B ^ 2 * qv)) :=
    mul_nonneg (mul_nonneg (by linarith) hG0.le) (by linarith)
  have h2 : 0 ≤ (D - m) * F * (C ^ 2 * qu + C * E * X + E ^ 2 * qv) :=
    mul_nonneg (mul_nonneg (by linarith) hF0.le) hg
  have h3 : 0 < 2 * F * G := by positivity
  have : 0 ≤ p * (1 - qu) + (1 - p) * qv - (1 - D) / 2 :=
    (mul_nonneg_iff_of_pos_left h3).mp (by rw [key]; linarith)
  linarith

lemma helstrom {L : ℕ} (u v : WordFock L) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℝ)
    (huv : inner (𝕜 := ℂ) u v = (k : ℂ)) (hk0 : 0 < k) (hk1 : k < 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLeast (binaryErrorValues p u v) ((1 - Real.sqrt (1 - 4 * p * (1 - p) * k ^ 2)) / 2) := by
  have hvu : inner (𝕜 := ℂ) v u = (k : ℂ) := by
    rw [← inner_conj_symm, huv, Complex.conj_ofReal]
  have huu : inner (𝕜 := ℂ) u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hvv : inner (𝕜 := ℂ) v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hpp1 : 4 * (p * (1 - p)) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hrel0 : 0 ≤ 1 - 4 * p * (1 - p) * k ^ 2 := by nlinarith
  set D := Real.sqrt (1 - 4 * p * (1 - p) * k ^ 2) with hDdef
  have hD2 : D ^ 2 = 1 - 4 * p * (1 - p) * k ^ 2 := Real.sq_sqrt hrel0
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDm : k * (2 * p - 1) < D := by nlinarith
  have hmD : 2 * p - 1 ≤ D := by nlinarith
  have hmD' : -(2 * p - 1) ≤ D := by nlinarith
  set m := 2 * p - 1 with hm
  set A := 1 - k + D - m * k with hA
  set B := 1 - k - D + m * k with hB
  set C := D - m * k - 1 - k with hC
  set E := D - m * k + 1 + k with hE
  set S := (D - k * m) ^ 2 + 1 - k ^ 2 with hS
  have hS0 : 0 < S := by nlinarith [sq_nonneg (D - k * m)]
  have hF : A ^ 2 + B ^ 2 + 2 * A * B * k = 2 * (1 - k) * S := by
    simp only [hA, hB, hS, hm]; ring
  have hG : C ^ 2 + E ^ 2 + 2 * C * E * k = 2 * (1 + k) * S := by
    simp only [hC, hE, hS, hm]; ring
  have hF0 : 0 < A ^ 2 + B ^ 2 + 2 * A * B * k := by rw [hF]; nlinarith
  have hG0 : 0 < C ^ 2 + E ^ 2 + 2 * C * E * k := by rw [hG]; nlinarith
  refine ⟨?_, ?_⟩
  · set f : WordFock L := (A : ℂ) • u + (B : ℂ) • v with hfdef
    have hf2 : ‖f‖ ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * k := norm_sq_comb u v A B k hu hv huv
    have hfpos : 0 < ‖f‖ := by
      rcases (norm_nonneg f).lt_or_eq with h | h
      · exact h
      · rw [← h] at hf2; nlinarith
    set w : WordFock L := ((‖f‖⁻¹ : ℝ) : ℂ) • f with hwdef
    have hw : ‖w‖ = 1 := by
      rw [hwdef, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hfpos), inv_mul_cancel₀ hfpos.ne']
    have hwx : ∀ x, inner (𝕜 := ℂ) w x = ((‖f‖⁻¹ : ℝ) : ℂ) * inner (𝕜 := ℂ) f x := by
      intro x; rw [hwdef, inner_smul_left, Complex.conj_ofReal]
    have hwu : inner (𝕜 := ℂ) w u = ((‖f‖⁻¹ * (A + B * k) : ℝ) : ℂ) := by
      rw [hwx, hfdef, inner_comb, huu, hvu]; push_cast; ring
    have hwv : inner (𝕜 := ℂ) w v = ((‖f‖⁻¹ * (A * k + B) : ℝ) : ℂ) := by
      rw [hwx, hfdef, inner_comb, huv, hvv]; push_cast; ring
    refine ⟨projEffect w hw, ?_⟩
    unfold binaryAverageError
    rw [projEffect_re, projEffect_re, hwu, hwv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow, inv_pow, hf2]
    have hatt : p * ((A ^ 2 + B ^ 2 + 2 * A * B * k) - (A + B * k) ^ 2) +
        (1 - p) * (A * k + B) ^ 2 = (A ^ 2 + B ^ 2 + 2 * A * B * k) * (1 - D) / 2 := by
      simp only [hA, hB, hm]
      linear_combination ((k - 1) * (-D + 2 * k * p - k)) * hD2
    field_simp
    linear_combination (-2 : ℝ) * hatt
  · rintro e ⟨T, rfl⟩
    unfold binaryAverageError
    have hf := T.atMostIdentity ((A : ℂ) • u + (B : ℂ) • v)
    rw [quad_re, norm_sq_comb u v A B k hu hv huv] at hf
    have hg := T.nonnegative ((C : ℂ) • u + (E : ℂ) • v)
    rw [quad_re] at hg
    exact helstrom_scalar p k D _ _ _ hD2 hmD hmD' hF0 hG0 hf hg

lemma normSq_coherentCoefficient (a : ℂ) (n : ℕ) :
    Complex.normSq (coherentCoefficient a n) =
      Real.exp (-Complex.normSq a) * Complex.normSq a ^ n / (n.factorial : ℝ) := by
  unfold coherentCoefficient
  rw [map_div₀, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, map_pow,
    Real.mul_self_sqrt (by positivity), ← Real.exp_add]
  ring_nf

lemma summable_poisson (r : ℝ) :
    Summable (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial : ℝ)) := by
  simpa [mul_div_assoc] using (Real.summable_pow_div_factorial r).mul_left (Real.exp (-r))

lemma summable_poisson_mean (r : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * (Real.exp (-r) * r ^ n / (n.factorial : ℝ))) := by
  rw [← summable_nat_add_iff 1]
  refine ((summable_poisson r).mul_left r).congr fun n => ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma poisson_nonneg (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ Real.exp (-r) * r ^ n / (n.factorial : ℝ) := by positivity

lemma word1_energy (z : Fin 1 → ℂ) :
    Summable (fun k : Fin 1 → ℕ =>
      (k 0 : ℝ) * Complex.normSq (coherentWordCoefficient z k)) := by
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.summable_iff]
  refine (summable_poisson_mean (Complex.normSq (z 0))).congr fun n => ?_
  simp [coherentWordCoefficient, normSq_coherentCoefficient]

lemma word2_energy (z : Fin 2 → ℂ) (j : Fin 2) :
    Summable (fun k : Fin 2 → ℕ =>
      (k j : ℝ) * Complex.normSq (coherentWordCoefficient z k)) := by
  rw [← (finTwoArrowEquiv ℕ).symm.summable_iff]
  have h0 := summable_poisson (Complex.normSq (z 0))
  have h1 := summable_poisson (Complex.normSq (z 1))
  have m0 := summable_poisson_mean (Complex.normSq (z 0))
  have m1 := summable_poisson_mean (Complex.normSq (z 1))
  have n0 := poisson_nonneg _ (Complex.normSq_nonneg (z 0))
  have n1 := poisson_nonneg _ (Complex.normSq_nonneg (z 1))
  fin_cases j
  · refine (m0.mul_of_nonneg h1 (fun n => mul_nonneg (Nat.cast_nonneg n) (n0 n)) n1).congr ?_
    rintro ⟨a, b⟩
    simp [coherentWordCoefficient, Fin.prod_univ_two, normSq_coherentCoefficient]
    ring
  · refine (h0.mul_of_nonneg m1 n0 (fun n => mul_nonneg (Nat.cast_nonneg n) (n1 n))).congr ?_
    rintro ⟨a, b⟩
    simp [coherentWordCoefficient, Fin.prod_univ_two, normSq_coherentCoefficient]
    ring

lemma energy_word1 (z : Fin 1 → ℂ) (h : CoherentWordRealized z) :
    HasFinitePhotonEnergy (coherentWord z) := by
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simpa [h.1] using word1_energy z

lemma normSq_smul_sub_le (c a b : ℂ) :
    Complex.normSq (c * (a - b)) ≤ Complex.normSq c * (2 * (Complex.normSq a + Complex.normSq b)) := by
  rw [map_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg c)
  simp only [Complex.normSq_eq_norm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma energy_comb (c : ℂ) (z1 z2 : Fin 2 → ℂ) (h1 : CoherentWordRealized z1)
    (h2 : CoherentWordRealized z2) :
    HasFinitePhotonEnergy (c • (coherentWord z1 - coherentWord z2)) := by
  intro j
  have hs := ((word2_energy z1 j).add (word2_energy z2 j)).mul_left
    (Complex.normSq c * 2)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg _)
    (Complex.normSq_nonneg _)) (fun k => ?_) hs
  have hk : (c • (coherentWord z1 - coherentWord z2) : WordFock 2) k =
      c * (coherentWordCoefficient z1 k - coherentWordCoefficient z2 k) := by
    rw [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, h1.1, h2.1, smul_eq_mul]
  rw [hk]
  have := mul_le_mul_of_nonneg_left (normSq_smul_sub_le c (coherentWordCoefficient z1 k)
    (coherentWordCoefficient z2 k)) (Nat.cast_nonneg (α := ℝ) (k j))
  linarith [this]

theorem main (alpha : ℂ) (halpha : alpha ≠ 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuasiBellCoherentRealized alpha ∧
    CoherentWordRealized ![alpha] ∧ CoherentWordRealized ![-alpha] ∧
    ‖quasiBellState alpha 1‖ = 1 ∧ ‖quasiBellState alpha 3‖ = 1 ∧
    HasFinitePhotonEnergy (quasiBellState alpha 1) ∧
    HasFinitePhotonEnergy (quasiBellState alpha 3) ∧
    HasFinitePhotonEnergy (coherentWord ![alpha]) ∧
    HasFinitePhotonEnergy (coherentWord ![-alpha]) ∧
    modeBPhaseShift Real.pi (quasiBellState alpha 1) = quasiBellState alpha 3 ∧
    IsLeast (binaryErrorValues p (quasiBellState alpha 1)
      (modeBPhaseShift Real.pi (quasiBellState alpha 1))) 0 ∧
    IsLeast (binaryErrorValues p (coherentWord ![alpha]) (coherentWord ![-alpha]))
      (coherentReadingError alpha p) ∧
    (0 < p → p < 1 → 0 < coherentReadingError alpha p) := by
  obtain ⟨hQ, h1, h3, hshift, horth⟩ := piPhaseOrthogonality alpha halpha
  obtain ⟨hA, hB, hinner⟩ := coherentAntipodalInner alpha
  obtain ⟨r1, r2, r3, r4⟩ := hQ
  have hr : 0 < Complex.normSq alpha := Complex.normSq_pos.mpr halpha
  have hk0 : 0 < Real.exp (-2 * Complex.normSq alpha) := Real.exp_pos _
  have hk1 : Real.exp (-2 * Complex.normSq alpha) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hk2 : Real.exp (-2 * Complex.normSq alpha) ^ 2 = Real.exp (-4 * Complex.normSq alpha) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have herr : coherentReadingError alpha p =
      (1 - Real.sqrt (1 - 4 * p * (1 - p) * Real.exp (-2 * Complex.normSq alpha) ^ 2)) / 2 := by
    rw [hk2]; rfl
  refine ⟨⟨r1, r2, r3, r4⟩, hA, hB, h1, h3, ?_, ?_, energy_word1 _ hA, energy_word1 _ hB,
    hshift, ?_, ?_, ?_⟩
  · exact energy_comb _ _ _ r1 r2
  · exact energy_comb _ _ _ r3 r4
  · rw [hshift]; exact orth_isLeast p hp0 hp1 _ _ h1 horth
  · rw [herr]; exact helstrom _ _ hA.2 hB.2 _ hinner hk0 hk1 p hp0 hp1
  · intro hp0' hp1'
    unfold coherentReadingError
    have hpos : 0 < 4 * p * (1 - p) * Real.exp (-4 * Complex.normSq alpha) := by
      have : 0 < 1 - p := by linarith
      positivity
    have : Real.sqrt (1 - 4 * p * (1 - p) * Real.exp (-4 * Complex.normSq alpha)) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by linarith)
    linarith

end QAlgorithms.Papers.Independent.Advance50.P36.PSKRoot

open QAlgorithms.Papers.Independent.Frontier30.P21
  (WordFock coherentWord CoherentWordRealized binaryErrorValues) in
open QAlgorithms.Papers.Independent.Advance50.P36 in
theorem solution (alpha : ℂ) (halpha : alpha ≠ 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuasiBellCoherentRealized alpha ∧
    CoherentWordRealized ![alpha] ∧ CoherentWordRealized ![-alpha] ∧
    ‖quasiBellState alpha 1‖ = 1 ∧ ‖quasiBellState alpha 3‖ = 1 ∧
    HasFinitePhotonEnergy (quasiBellState alpha 1) ∧
    HasFinitePhotonEnergy (quasiBellState alpha 3) ∧
    HasFinitePhotonEnergy (coherentWord ![alpha]) ∧
    HasFinitePhotonEnergy (coherentWord ![-alpha]) ∧
    modeBPhaseShift Real.pi (quasiBellState alpha 1) = quasiBellState alpha 3 ∧
    IsLeast (binaryErrorValues p (quasiBellState alpha 1)
      (modeBPhaseShift Real.pi (quasiBellState alpha 1))) 0 ∧
    IsLeast (binaryErrorValues p (coherentWord ![alpha]) (coherentWord ![-alpha]))
      (coherentReadingError alpha p) ∧
    (0 < p → p < 1 → 0 < coherentReadingError alpha p) :=
  QAlgorithms.Papers.Independent.Advance50.P36.PSKRoot.main alpha halpha p hp0 hp1
