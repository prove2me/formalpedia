-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.permCode_fourierRepetition
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:29:18.146516+00:00
-- url     : https://prove2.me/submissions/74c33f76-ece5-4edd-8b95-880d868018d8

import Definitions.hex_df.hex_9b.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

lemma pc_exc_le {d M : ℕ} (hd : 2 ≤ d) (x : Fin M → Fin d) :
    totalQuditExcitation x ≤ (d - 1) * M := by
  unfold totalQuditExcitation
  calc ∑ i, (x i).val ≤ ∑ _i : Fin M, (d - 1) :=
        Finset.sum_le_sum (fun i _ => by have := (x i).isLt; omega)
    _ = (d - 1) * M := by simp [mul_comm]

lemma pc_count_pos {d M : ℕ} (x : Fin M → Fin d) :
    0 < extendedCount d M (totalQuditExcitation x) := by
  unfold extendedCount
  apply Finset.card_pos.mpr
  exact ⟨x, by simp⟩

lemma pc_sqrt_pow (d M : ℕ) : Real.sqrt ((d : ℝ) ^ M) = Real.sqrt d ^ M := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  rw [← mul_pow, Real.mul_self_sqrt (by positivity)]

lemma pc_factor_sum (d : ℕ) (mu : ℕ) {M : ℕ} (x : Fin M → Fin d) :
    ∏ i, quditFourierFactor d mu (x i).val = quditFourierFactor d mu (totalQuditExcitation x) := by
  unfold quditFourierFactor totalQuditExcitation
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]

lemma pc_perm_eq {d M : ℕ} (hd : 2 ≤ d) (mu : Fin d) (x : Fin M → Fin d) :
    permCode d M mu x = quditFourierFactor d mu.val (totalQuditExcitation x) /
      ((Real.sqrt d : ℝ) : ℂ) ^ M := by
  unfold permCode
  have hle := pc_exc_le hd x
  rw [Finset.sum_eq_single (⟨totalQuditExcitation x, by omega⟩ : Fin ((d - 1) * M + 1))]
  · unfold extendedCoefficients extendedVector
    simp only [if_true]
    have hc : (0:ℝ) < Real.sqrt (extendedCount d M (totalQuditExcitation x)) :=
      Real.sqrt_pos.mpr (by exact_mod_cast pc_count_pos x)
    have hd0 : (0:ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    rw [pc_sqrt_pow]
    push_cast
    have hc' : ((Real.sqrt (extendedCount d M (totalQuditExcitation x)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hc.ne'
    have hd' : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    field_simp
  · intro m _ hm
    unfold extendedVector
    rw [if_neg, mul_zero]
    intro h
    apply hm
    ext
    exact h.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pc_main1 {d M : ℕ} (hd : 2 ≤ d) (mu : Fin d) : permCode d M mu = fourierProduct d M mu := by
  funext x
  rw [pc_perm_eq hd]
  unfold fourierProduct
  rw [Finset.prod_div_distrib, pc_factor_sum]
  simp

lemma pc_geom {d : ℕ} (hd : 2 ≤ d) (mu nu : Fin d) :
    (∑ j : Fin d, conj (quditFourierFactor d mu.val j.val / ((Real.sqrt d : ℝ) : ℂ)) *
      (quditFourierFactor d nu.val j.val / ((Real.sqrt d : ℝ) : ℂ))) = if mu = nu then 1 else 0 := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  set ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((nu.val : ℝ) - mu.val) / d)) with hζ
  have hterm : ∀ j : Fin d, conj (quditFourierFactor d mu.val j.val / ((Real.sqrt d : ℝ) : ℂ)) *
      (quditFourierFactor d nu.val j.val / ((Real.sqrt d : ℝ) : ℂ)) = ζ ^ j.val / d := by
    intro j
    unfold quditFourierFactor
    rw [map_div₀, ← Complex.exp_conj, Complex.conj_ofReal, div_mul_div_comm, ← Complex.exp_add,
      hζ, ← Complex.exp_nat_mul]
    have hs : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = d := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdpos.le]; simp
    rw [hs]
    congr 2
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_natCast]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) d]
  by_cases h : mu = nu
  · subst h
    have : ζ = 1 := by rw [hζ]; simp
    rw [this]; simp [hdc]
  · rw [if_neg h]
    have hζd : ζ ^ d = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(nu.val : ℤ) - mu.val, ?_⟩
      push_cast
      field_simp
    have hζ1 : ζ ≠ 1 := by
      rw [hζ]
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : ((nu.val : ℂ) - mu.val) = n * d := by
        have h3 : Complex.I * (2 * Real.pi) * (((nu.val : ℂ) - mu.val) / d) =
            Complex.I * (2 * Real.pi) * n := by
          rw [← sub_eq_zero]; rw [← sub_eq_zero] at hn
          rw [← hn]; push_cast; ring
        have h4 := mul_left_cancel₀ (by simp [hpi, Complex.I_ne_zero]) h3
        field_simp at h4
        rw [h4]; ring
      have h5 : ((nu.val : ℤ) - mu.val) = n * d := by exact_mod_cast h2
      have hmu := mu.isLt; have hnu := nu.isLt
      have hne : (nu.val : ℤ) ≠ mu.val := by
        intro e; apply h; ext; exact_mod_cast e.symm
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · have : n * (d:ℤ) ≤ -1 * d := by nlinarith
        omega
      · subst hn0; omega
      · have : 1 * (d:ℤ) ≤ n * d := by nlinarith
        omega
    have hg := mul_neg_geom_sum ζ d
    rw [hζd, sub_self] at hg
    have h0 : ∑ i ∈ Finset.range d, ζ ^ i = 0 := by
      rcases mul_eq_zero.mp hg with h' | h'
      · exact absurd (sub_eq_zero.mp h').symm hζ1
      · exact h'
    rw [h0, zero_div]

theorem solution (d M : ℕ) (hd : 2 ≤ d) (hM : 0 < M) :
    (∀ mu : Fin d, permCode d M mu = fourierProduct d M mu) ∧
    (∀ mu nu : Fin d,
      (∑ x : Fin M → Fin d, conj (permCode d M mu x) * permCode d M nu x) =
        if mu = nu then 1 else 0) := by
  refine ⟨fun mu => pc_main1 hd mu, fun mu nu => ?_⟩
  rw [pc_main1 hd, pc_main1 hd]
  unfold fourierProduct
  simp_rw [map_prod, ← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset (Fin d)))
    (fun (_ : Fin M) (j : Fin d) => conj (quditFourierFactor d mu.val j.val / ((Real.sqrt d : ℝ) : ℂ)) *
      (quditFourierFactor d nu.val j.val / ((Real.sqrt d : ℝ) : ℂ)))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp_rw [pc_geom hd]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · simp
  · exact zero_pow hM.ne'
