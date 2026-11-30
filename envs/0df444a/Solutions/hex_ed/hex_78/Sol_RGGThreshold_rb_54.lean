-- Prove2me | solution 1 for RGGThreshold.rb_54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:17.645473+00:00
-- url     : https://prove2.me/submissions/100a6ee7-9569-4189-9cb3-657fbd9d3093

import Theorems.hex_87.hex_ed.Thm_RGGThreshold_rb_74
import Theorems.hex_a4.hex_a0.Thm_RGGThreshold_lemma_4_1

open MeasureTheory
open RGGThreshold

namespace RBS54

lemma gaussCDF_pos (t : ℝ) : 0 < gaussCDF t := by
  unfold gaussCDF
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  have h : (ProbabilityTheory.gaussianReal 0 1) (Set.Iic t) ≠ 0 := by
    intro h0
    have := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h0
    simp [Real.volume_Iic] at this
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

lemma PhiS_pos {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (s : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : 0 < PhiS p d H s W i j := by
  unfold PhiS; split_ifs <;> exact gaussCDF_pos _

lemma phiProd_pos {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (lo s : ℕ)
    (W : Fin n → Fin n → ℝ) : 0 < phiProd p d H lo s W := by
  unfold phiProd
  apply Finset.prod_pos; intro i _; apply Finset.prod_pos; intro j _
  split_ifs
  · exact PhiS_pos _ _ _ _ _ _ _
  · exact one_pos

lemma tW_colUpd_lt {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (i k : Fin n)
    (hk : k < v) : tW (colUpd t v u) i k = tW t i k := by
  have hkv : k ≠ v := ne_of_lt hk
  unfold tW colUpd
  by_cases h1 : k < i
  · simp only [if_pos h1, if_neg hkv]
    congr 1
    apply Finset.prod_congr rfl; intro l _
    by_cases hl : l < k
    · simp [hl, ne_of_lt (hl.trans hk)]
    · simp [hl]
  · by_cases h2 : k = i
    · subst h2
      simp only [lt_irrefl, if_false, if_true]
      apply Finset.prod_congr rfl; intro l _
      by_cases hl : l < k
      · simp [hl, ne_of_lt (hl.trans hk)]
      · simp [hl]
    · simp [h1, h2]

lemma tW_colUpd_eq {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (i : Fin n)
    (hvi : v < i) : tW (colUpd t v u) i v = xco t v u i := by
  unfold tW colUpd xco rres
  simp only [if_pos hvi, if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl; intro l _
  by_cases hl : l < v
  · have hl' : l.val < v.val := hl
    simp [hl, hl', ne_of_lt hl]
  · have hl' : ¬ l.val < v.val := hl
    simp [hl, hl']

lemma ipUpTo_succ {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (i j : Fin n)
    (hvi : v < i) (hvj : v < j) :
    ipUpTo (v.val + 1) (tW (colUpd t v u)) i j =
      ipUpTo v.val (tW t) i j + xco t v u i * xco t v u j := by
  unfold ipUpTo
  have : ∀ k : Fin n, (if k.val < v.val + 1 then tW (colUpd t v u) i k * tW (colUpd t v u) j k
      else 0) = (if k.val < v.val then tW t i k * tW t j k else 0) +
        (if v = k then xco t v u i * xco t v u j else 0) := by
    intro k
    rcases lt_trichotomy k v with hk | hk | hk
    · have hk' : k.val < v.val := hk
      rw [if_pos (by omega), if_pos hk', if_neg (ne_of_lt hk).symm,
        tW_colUpd_lt t v u i k hk, tW_colUpd_lt t v u j k hk, add_zero]
    · subst hk
      rw [if_pos (by omega), if_neg (lt_irrefl _), if_pos rfl, zero_add,
        tW_colUpd_eq t k u i hvi, tW_colUpd_eq t k u j hvj]
    · have hk' : v.val < k.val := hk
      rw [if_neg (by omega), if_neg (by omega), if_neg (ne_of_lt hk)]
      simp
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Per-pair bound from Lemma 4.1 (6). -/
lemma phi_pair {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (s : ℕ)
    (W W' : Fin n → Fin n → ℝ) (i j : Fin n) (y : ℝ)
    (hip : ipUpTo (s + 1) W' i j = ipUpTo s W i j + y) :
    PhiS p d H (s + 1) W' i j ≤ PhiS p d H s W i j *
      Real.exp (lamS p d H s W i j * (Real.sqrt d * y) -
        millsLam (alphaS p d H s W i j) * (millsLam (alphaS p d H s W i j) +
          alphaS p d H s W i j) * (Real.sqrt d * y) ^ 2 / 2 + |Real.sqrt d * y| ^ 3) := by
  unfold PhiS lamS
  by_cases h : H.Adj i j
  · simp only [if_pos h]
    have hα : alphaS p d H s W i j = -zp p + Real.sqrt d * ipUpTo s W i j := by
      unfold alphaS; rw [if_pos h]
    rw [hα, hip]
    have := (lemma_4_1 (-zp p + Real.sqrt d * ipUpTo s W i j) (Real.sqrt d * y)).2
    convert this using 2
    · ring_nf
    · ring_nf
  · simp only [if_neg h]
    have hα : alphaS p d H s W i j = zp p - Real.sqrt d * ipUpTo s W i j := by
      unfold alphaS; rw [if_neg h]
    rw [hα, hip]
    have := (lemma_4_1 (zp p - Real.sqrt d * ipUpTo s W i j) (-(Real.sqrt d * y))).2
    rw [abs_neg] at this
    convert this using 2
    · ring_nf
    · ring_nf

end RBS54

namespace RBS54

lemma ite_mul_ite (c : Prop) [Decidable c] (a b : ℝ) :
    (if c then a * b else 1) = (if c then a else 1) * (if c then b else 1) := by
  split_ifs <;> simp

/-- Product of the Φ-ratios (Claim 7.1 with Lemma 4.1 (6)). -/
lemma phiProd_ratio {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (t : Fin n → Fin n → ℝ)
    (v : Fin n) (u : Fin n → ℝ) :
    phiProd p d H (v.val + 1) (v.val + 1) (tW (colUpd t v u)) /
        phiProd p d H (v.val + 1) v.val (tW t) ≤
      Real.exp (∑ i : Fin n, ∑ j : Fin n, if v < i ∧ i < j then
        (lamS p d H v.val (tW t) i j * (Real.sqrt d * (xco t v u i * xco t v u j)) -
          millsLam (alphaS p d H v.val (tW t) i j) * (millsLam (alphaS p d H v.val (tW t) i j) +
            alphaS p d H v.val (tW t) i j) * (Real.sqrt d * (xco t v u i * xco t v u j)) ^ 2 / 2 +
          |Real.sqrt d * (xco t v u i * xco t v u j)| ^ 3) else 0) := by
  rw [div_le_iff₀ (phiProd_pos _ _ _ _ _ _)]
  have hc : ∀ i : Fin n, (v.val + 1 ≤ i.val ↔ v < i) := fun i => by
    rw [Fin.lt_def]; omega
  unfold phiProd
  simp only [hc]
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _; apply Finset.prod_nonneg; intro j _
    split_ifs
    · exact (PhiS_pos _ _ _ _ _ _ _).le
    · exact zero_le_one
  intro i _
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j _
    split_ifs
    · exact (PhiS_pos _ _ _ _ _ _ _).le
    · exact zero_le_one
  intro j _
  by_cases h : v < i ∧ i < j
  · rw [if_pos h, if_pos h, if_pos h]
    rw [mul_comm (Real.exp _)]
    exact phi_pair p d H v.val (tW t) (tW (colUpd t v u)) i j _
      (ipUpTo_succ t v u i j h.1 (h.1.trans h.2))
  · rw [if_neg h, if_neg h, if_neg h]; simp

/-- Claim 7.3: the change of `Z`. -/
lemma Zs_diff {n : ℕ} (p : ℝ) (d : ℕ) (hd : 0 < d) (H : SimpleGraph (Fin n))
    (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) :
    Zs p H (v.val + 1) (tW (colUpd t v u)) - Zs p H v.val (tW t) =
      (∑ i : Fin n, ∑ j : Fin n, if v < i ∧ i < j then
        qS p d H v i j * (Real.sqrt d * (xco t v u i * xco t v u j)) else 0) -
      Avert p H v (tW t) := by
  set x := xco t v u
  have key : ∀ i j r : Fin n,
      (if v.val + 1 ≤ i.val ∧ i < j ∧ v.val + 1 ≤ r.val then
        lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) *
          ipUpTo (v.val + 1) (tW (colUpd t v u)) i j else 0) =
      (if v.val ≤ i.val ∧ i < j ∧ v.val ≤ r.val then
        lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) *
          ipUpTo v.val (tW t) i j else 0) -
      (if v ≤ i ∧ i < j ∧ v ≤ r ∧ (i = v ∨ r = v) then
        lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) *
          ipUpTo v.val (tW t) i j else 0) +
      (if v < r then (if v < i ∧ i < j then
        lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) * (x i * x j)
          else 0) else 0) := by
    intro i j r
    have e1 : (v ≤ i) ↔ v.val ≤ i.val := Fin.le_def
    have e2 : (v ≤ r) ↔ v.val ≤ r.val := Fin.le_def
    have e3 : (v < i) ↔ v.val < i.val := Fin.lt_def
    have e4 : (v < r) ↔ v.val < r.val := Fin.lt_def
    have e5 : (i = v) ↔ i.val = v.val := Fin.ext_iff
    have e6 : (r = v) ↔ r.val = v.val := Fin.ext_iff
    by_cases hc' : v.val + 1 ≤ i.val ∧ i < j ∧ v.val + 1 ≤ r.val
    · have hvi : v < i := e3.2 (by omega)
      have hvj : v < j := hvi.trans hc'.2.1
      rw [if_pos hc', ipUpTo_succ t v u i j hvi hvj, if_pos ⟨by omega, hc'.2.1, by omega⟩,
        if_neg (by rw [e1, e2, e5, e6]; omega), if_pos (e4.2 (by omega)), if_pos ⟨hvi, hc'.2.1⟩]
      ring
    · rw [if_neg hc']
      by_cases hc : v.val ≤ i.val ∧ i < j ∧ v.val ≤ r.val
      · have hA : v ≤ i ∧ i < j ∧ v ≤ r ∧ (i = v ∨ r = v) := by
          refine ⟨e1.2 hc.1, hc.2.1, e2.2 hc.2.2, ?_⟩
          rw [e5, e6]; omega
        rw [if_pos hc, if_pos hA]
        have : ¬ (v < r ∧ v < i ∧ i < j) := by rw [e3, e4]; omega
        by_cases h4 : v < r
        · rw [if_pos h4, if_neg (by tauto)]; ring
        · rw [if_neg h4]; ring
      · rw [if_neg hc, if_neg (by rw [e1, e2]; omega)]
        by_cases h4 : v < r
        · rw [if_pos h4, if_neg (by rw [e3]; rw [e4] at h4; omega)]; ring
        · rw [if_neg h4]; ring
  have hsum : ∀ i j : Fin n, (∑ r : Fin n, if v < r then (if v < i ∧ i < j then
        lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) * (x i * x j)
          else 0) else 0) =
      if v < i ∧ i < j then qS p d H v i j * (Real.sqrt d * (x i * x j)) else 0 := by
    intro i j
    by_cases h : v < i ∧ i < j
    · simp only [if_pos h]
      have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
      unfold qS
      rw [show lam p H i j * (zp p - lam p H i j) *
            (∑ r : Fin n, if v < r then lam p H i r * lam p H j r else 0) / Real.sqrt d *
            (Real.sqrt d * (x i * x j)) =
          (∑ r : Fin n, if v < r then lam p H i r * lam p H j r else 0) *
            (lam p H i j * (zp p - lam p H i j) * (x i * x j)) by field_simp]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      split_ifs <;> ring
    · simp [if_neg h]
  unfold Zs Avert
  simp_rw [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
  ring

end RBS54

namespace RBS54

lemma pointwise {n : ℕ} (p : ℝ) (d : ℕ) (hd : 0 < d) (H : SimpleGraph (Fin n))
    (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ)
    (htr : truncW d (v.val + 1) (tW (colUpd t v u))) :
    phiProd p d H (v.val + 1) (v.val + 1) (tW (colUpd t v u)) /
        phiProd p d H (v.val + 1) v.val (tW t) *
      Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)) - Zs p H v.val (tW t)) ≤
    Real.exp (Sstar p d H v (tW t) (xtr d t v u) - Avert p H v (tW t) +
      (n : ℝ) ^ 2 * (Real.sqrt d * ((10 * Real.sqrt (Real.log d / d)) *
        (10 * Real.sqrt (Real.log d / d)))) ^ 3) := by
  set b := 10 * Real.sqrt (Real.log d / d) with hb
  have hb0 : 0 ≤ b := by positivity
  set x := xco t v u with hxdef
  have hx : ∀ i, v < i → |x i| ≤ b := by
    intro i hi
    have hi' : v.val < i.val := hi
    have := htr i v rfl (by omega)
    rwa [tW_colUpd_eq t v u i hi] at this
  have hxt : ∀ i, v < i → xtr d t v u i = x i := by
    intro i hi; unfold xtr; rw [if_pos (hx i hi)]
  have hS : Sstar p d H v (tW t) (xtr d t v u) = Sstar p d H v (tW t) x := by
    unfold Sstar
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · rw [hxt i h.1, hxt j (h.1.trans h.2)]
    · rfl
  set T := ∑ i : Fin n, ∑ j : Fin n, if v < i ∧ i < j then
        (lamS p d H v.val (tW t) i j * (Real.sqrt d * (x i * x j)) -
          millsLam (alphaS p d H v.val (tW t) i j) * (millsLam (alphaS p d H v.val (tW t) i j) +
            alphaS p d H v.val (tW t) i j) * (Real.sqrt d * (x i * x j)) ^ 2 / 2 +
          |Real.sqrt d * (x i * x j)| ^ 3) else 0 with hT
  set Q := ∑ i : Fin n, ∑ j : Fin n, if v < i ∧ i < j then
        qS p d H v i j * (Real.sqrt d * (x i * x j)) else 0 with hQ
  set Cube := ∑ i : Fin n, ∑ j : Fin n, if v < i ∧ i < j then
        |Real.sqrt d * (x i * x j)| ^ 3 else 0 with hCube
  have hTQ : T + Q = Sstar p d H v (tW t) x + Cube := by
    rw [hT, hQ, hCube]; unfold Sstar
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  have hCube_le : Cube ≤ (n : ℝ) ^ 2 * (Real.sqrt d * (b * b)) ^ 3 := by
    have hK : 0 ≤ Real.sqrt d * (b * b) := by positivity
    calc Cube ≤ ∑ _i : Fin n, ∑ _j : Fin n, (Real.sqrt d * (b * b)) ^ 3 := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          split_ifs with h
          · apply pow_le_pow_left₀ (abs_nonneg _)
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact mul_le_mul (hx i h.1) (hx j (h.1.trans h.2)) (abs_nonneg _) hb0
          · positivity
      _ = (n : ℝ) ^ 2 * (Real.sqrt d * (b * b)) ^ 3 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  rw [Zs_diff p d hd H t v u, hS]
  calc phiProd p d H (v.val + 1) (v.val + 1) (tW (colUpd t v u)) /
        phiProd p d H (v.val + 1) v.val (tW t) * Real.exp (Q - Avert p H v (tW t))
      ≤ Real.exp T * Real.exp (Q - Avert p H v (tW t)) :=
        mul_le_mul_of_nonneg_right (phiProd_ratio p d H t v u) (Real.exp_pos _).le
    _ = Real.exp (Sstar p d H v (tW t) x + Cube - Avert p H v (tW t)) := by
        rw [← Real.exp_add, ← hTQ]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.2; linarith

lemma three_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The cube error is absorbed into the first term of `Rerr`. -/
lemma absorb (n d : ℕ) (p : ℝ) (B : ℕ) (hn : 3 ≤ n)
    (hp : (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p) (hd : (n : ℝ) ^ (12 / 5 : ℝ) ≤ d) :
    (n : ℝ) ^ 2 * (Real.sqrt d * ((10 * Real.sqrt (Real.log d / d)) *
        (10 * Real.sqrt (Real.log d / d)))) ^ 3 ≤
      1728 * 10 ^ 6 * Real.log n ^ B * Rerr n d p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 1 ≤ Real.log n ^ B := one_le_pow₀ (three_le_log hn)
  have hr0 : 0 ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
  have hp1 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p := le_trans (le_mul_of_one_le_right hr0 hL) hp
  have hp0 : 0 ≤ p := le_trans hr0 hp1
  have hD1 : (1 : ℝ) ≤ d := by
    refine le_trans ?_ hd
    exact Real.one_le_rpow hn1 (by norm_num)
  have hD0 : (0 : ℝ) < d := by linarith
  set D : ℝ := (d : ℝ) with hDdef
  set s := Real.sqrt D with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hD0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hD1
  have hsD : s ^ 2 = D := Real.sq_sqrt hD0.le
  have hlogD : Real.log D = 2 * Real.log s := by
    rw [← hsD, Real.log_pow]; norm_num
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hbb : (10 * Real.sqrt (Real.log D / D)) * (10 * Real.sqrt (Real.log D / D)) =
      100 * (Real.log D / D) := by
    have : 0 ≤ Real.log D / D := div_nonneg (by rw [hlogD]; positivity) hD0.le
    rw [show (10 * Real.sqrt (Real.log D / D)) * (10 * Real.sqrt (Real.log D / D)) =
      100 * (Real.sqrt (Real.log D / D) * Real.sqrt (Real.log D / D)) by ring,
      Real.mul_self_sqrt this]
  -- (log s)^3 ≤ 216 √s
  have hlog6 : Real.log s ≤ s ^ (1 / 6 : ℝ) / (1 / 6) := Real.log_le_rpow_div hs0.le (by norm_num)
  have hcube : Real.log s ^ 3 ≤ 216 * Real.sqrt s := by
    have h1 : Real.log s ^ 3 ≤ (s ^ (1 / 6 : ℝ) / (1 / 6)) ^ 3 :=
      pow_le_pow_left₀ hlogs0 hlog6 3
    have h2 : (s ^ (1 / 6 : ℝ) / (1 / 6)) ^ 3 = 216 * Real.sqrt s := by
      rw [Real.sqrt_eq_rpow, show s ^ (1 / 6 : ℝ) / (1 / 6) = 6 * s ^ (1 / 6 : ℝ) by ring,
        mul_pow, ← Real.rpow_natCast (s ^ (1 / 6 : ℝ)), ← Real.rpow_mul hs0.le]
      norm_num
    linarith
  -- n ≤ p s
  have hps : (n : ℝ) ≤ p * s := by
    have hsq : (n : ℝ) ^ 2 ≤ (p * s) ^ 2 := by
      have e1 : ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 * (n : ℝ) ^ (12 / 5 : ℝ) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        norm_num
      rw [mul_pow, hsD, ← e1]
      exact mul_le_mul (pow_le_pow_left₀ hr0 hp1 2) hd (by positivity) (by positivity)
    nlinarith [hsq, mul_nonneg hp0 hs0.le, hn0]
  -- √n √s ≤ √p s
  have hkey : Real.sqrt n * Real.sqrt s ≤ Real.sqrt p * s := by
    rw [← Real.sqrt_mul hn0.le]
    have : Real.sqrt p * s = Real.sqrt (p * s * s) := by
      rw [show p * s * s = p * (s * s) by ring, Real.sqrt_mul hp0, Real.sqrt_mul_self hs0.le]
    rw [this]
    apply Real.sqrt_le_sqrt
    nlinarith
  -- Rerr lower bound
  have hR : (n : ℝ) * Real.sqrt n * Real.sqrt p / s ^ 2 ≤ Rerr n d p := by
    unfold Rerr
    have e1 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
    have e2 : p ^ (1 / 2 : ℝ) = Real.sqrt p := (Real.sqrt_eq_rpow p).symm
    rw [e1, e2, hsD]
    have : 0 ≤ ((n : ℝ) ^ 3 * p ^ 2 + (n : ℝ) ^ (5 / 2 : ℝ)) / (d : ℝ) ^ (3 / 2 : ℝ) +
        (n : ℝ) ^ 4 * p ^ 2 / (d : ℝ) ^ 2 := by positivity
    linarith
  -- main chain
  rw [hbb]
  have hsD' : Real.sqrt D * (100 * (Real.log D / D)) = 100 * Real.log D / s := by
    rw [← hs, ← hsD]; field_simp
  rw [hsD', hlogD]
  have hRpos : 0 ≤ Rerr n d p := le_trans (by positivity) hR
  calc (n : ℝ) ^ 2 * (100 * (2 * Real.log s) / s) ^ 3
      = 8 * 10 ^ 6 * (n : ℝ) ^ 2 * Real.log s ^ 3 / s ^ 3 := by ring
    _ ≤ 8 * 10 ^ 6 * (n : ℝ) ^ 2 * (216 * Real.sqrt s) / s ^ 3 := by
        gcongr
    _ = 1728 * 10 ^ 6 * ((n : ℝ) * Real.sqrt n * (Real.sqrt n * Real.sqrt s)) / s ^ 3 := by
        rw [show (n : ℝ) ^ 2 = n * (Real.sqrt n * Real.sqrt n) by
          rw [Real.mul_self_sqrt hn0.le]; ring]
        ring
    _ ≤ 1728 * 10 ^ 6 * ((n : ℝ) * Real.sqrt n * (Real.sqrt p * s)) / s ^ 3 := by
        gcongr
    _ = 1728 * 10 ^ 6 * ((n : ℝ) * Real.sqrt n * Real.sqrt p / s ^ 2) := by
        field_simp
    _ ≤ 1728 * 10 ^ 6 * Rerr n d p := by gcongr
    _ ≤ 1728 * 10 ^ 6 * Real.log n ^ B * Rerr n d p := by
        have := mul_le_mul_of_nonneg_right hL hRpos
        nlinarith

end RBS54

namespace RBS54

lemma xtr_meas {n : ℕ} (d : ℕ) (t : Fin n → Fin n → ℝ) (v : Fin n) :
    Measurable (fun u => xtr d t v u) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  unfold xtr xco
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

lemma xtr_mem {n : ℕ} (d : ℕ) (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) :
    xtr d t v u ∈ Set.pi Set.univ (fun _ : Fin n =>
      Set.Icc (-(10 * Real.sqrt (Real.log d / d))) (10 * Real.sqrt (Real.log d / d))) := by
  intro i _
  have hb0 : 0 ≤ 10 * Real.sqrt (Real.log d / d) := by positivity
  unfold xtr
  split_ifs with h
  · exact abs_le.mp h
  · exact ⟨by linarith, hb0⟩

lemma Sstar_cont {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) : Continuous (fun x => Sstar p d H v W x) := by
  unfold Sstar
  refine continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => ?_))
  by_cases h : v < i ∧ i < j
  · simp only [h, and_self, if_true]
    fun_prop
  · simp only [h, if_false]
    exact continuous_const

lemma integrable_exp_Sstar {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (t : Fin n → Fin n → ℝ) (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] :
    Integrable (fun u => Real.exp (Sstar p d H v W (xtr d t v u))) μ := by
  set b := 10 * Real.sqrt (Real.log d / d)
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-b) b)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp (Sstar_cont p d H v W)).continuousOn)
  refine Integrable.of_bound
    (((Real.continuous_exp.comp (Sstar_cont p d H v W)).measurable.comp
      (xtr_meas d t v)).aestronglyMeasurable) M (ae_of_all _ (fun u => ?_))
  exact hM _ (xtr_mem d t v u)

end RBS54

open MeasureTheory RGGThreshold RBS54 in
open Classical in
theorem solution : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    ∫ u, (if truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      then phiProd p d H (v.val + 1) (v.val + 1) (tW (colUpd t v u)) /
          phiProd p d H (v.val + 1) v.val (tW t) *
        Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)) - Zs p H v.val (tW t))
      else 0) ∂(starLaw n d τ H v t) ≤
    Real.exp (lsumStep p d H v + C * Real.log n ^ B * Rerr n d p) := by
  intro K hK
  obtain ⟨C74, B74, N74, hC74, h74⟩ := rb_74 K hK
  refine ⟨C74 + 1728 * 10 ^ 6, B74, max N74 3, by positivity, ?_⟩
  intro n hn p hp hp3 d hdC hd125 hd3 τ hτ H hH v hv t ht
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N74 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 ≤ Real.log n ^ B74 := pow_nonneg (Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ n by omega))) _
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  have hdC' : C74 * (n : ℝ) ^ 2 * p * Real.log n ^ B74 ≤ d := by
    have : 0 ≤ 1728 * 10 ^ 6 * (n : ℝ) ^ 2 * p * Real.log n ^ B74 := by positivity
    nlinarith
  have hdpos : 0 < d := by
    have : (0 : ℝ) < (n : ℝ) ^ (12 / 5 : ℝ) := by positivity
    exact_mod_cast (lt_of_lt_of_le this hd125)
  have h74' := h74 n hnN p hp hp3 d hdC' hd125 hd3 τ hτ H hH v hv t ht
  set E := (n : ℝ) ^ 2 * (Real.sqrt d * ((10 * Real.sqrt (Real.log d / d)) *
        (10 * Real.sqrt (Real.log d / d)))) ^ 3 with hE
  have habs := absorb n d p B74 hn3 hp hd125
  set A := Avert p H v (tW t)
  set μ := starLaw n d τ H v t
  have hint := integrable_exp_Sstar p d H v (tW t) t μ
  calc _ ≤ ∫ u, Real.exp (-A + E) * Real.exp (Sstar p d H v (tW t) (xtr d t v u)) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun u => ?_)) (hint.const_mul _)
          (ae_of_all _ (fun u => ?_))
        · dsimp only
          split_ifs
          · exact mul_nonneg (div_nonneg (phiProd_pos _ _ _ _ _ _).le
              (phiProd_pos _ _ _ _ _ _).le) (Real.exp_pos _).le
          · exact le_refl _
        · dsimp only
          split_ifs with hc
          · have := pointwise p d hdpos H t v u hc.1
            rw [← Real.exp_add]
            refine this.trans (le_of_eq ?_)
            congr 1
            ring
          · positivity
    _ = Real.exp (-A + E) * ∫ u, Real.exp (Sstar p d H v (tW t) (xtr d t v u)) ∂μ := by
        rw [integral_const_mul]
    _ ≤ Real.exp (-A + E) * Real.exp (A + lsumStep p d H v + C74 * Real.log n ^ B74 *
          Rerr n d p) := mul_le_mul_of_nonneg_left h74' (Real.exp_pos _).le
    _ = Real.exp (lsumStep p d H v + C74 * Real.log n ^ B74 * Rerr n d p + E) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (lsumStep p d H v + (C74 + 1728 * 10 ^ 6) * Real.log n ^ B74 *
          Rerr n d p) := by
        apply Real.exp_le_exp.mpr
        nlinarith
