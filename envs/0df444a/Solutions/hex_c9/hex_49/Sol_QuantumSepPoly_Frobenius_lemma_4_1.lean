-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:47:19.826666+00:00
-- url     : https://prove2.me/submissions/7c414500-a41d-4076-ace3-4f00642b5f60

import Definitions.hex_ac.hex_57.Def_QuantumSepPoly_Frobenius_Quartic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace A8L41

open QuantumSepPoly.Frobenius

/-- The inner product `⟨u, v⟩ = Σ conj(u_a) v_a`. -/
noncomputable def dot {d : ℕ} (u v : Vec d) : ℂ := ∑ a, star (u a) * v a

/-- The primitive root `ζ = e^{2πi/d}`. -/
noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- The Fourier vectors `w_j(a) = ζ^{ja}`. -/
noncomputable def fw {d : ℕ} (j : Fin d) : Vec d := fun a => zeta d ^ (j.val * a.val)

lemma zeta_norm (d : ℕ) : ‖zeta d‖ = 1 := by
  unfold zeta
  rw [show 2 * (Real.pi : ℂ) * Complex.I / d = ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma fw_norm {d : ℕ} (j a : Fin d) : ‖fw j a‖ = 1 := by
  unfold fw
  rw [norm_pow, zeta_norm, one_pow]

lemma star_zeta (d : ℕ) : star (zeta d) = (zeta d)⁻¹ := by
  have h := zeta_norm d
  have h1 : star (zeta d) * zeta d = 1 := by
    rw [Complex.star_def, Complex.conj_mul', h]
    simp
  exact eq_inv_of_mul_eq_one_left h1

lemma zeta_ne (d : ℕ) : zeta d ≠ 0 := by
  intro h0; have := zeta_norm d; rw [h0, norm_zero] at this; exact zero_ne_one this

lemma fw_orth {d : ℕ} (hd : 0 < d) (a b : Fin d) :
    ∑ j : Fin d, star (fw j a) * fw j b = if a = b then (d : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have hzeta : zeta d = Complex.exp (2 * Real.pi * Complex.I / d) := rfl
  set x : ℂ := zeta d ^ ((b.val : ℤ) - a.val) with hx
  have hterm : ∀ j : Fin d, star (fw j a) * fw j b = x ^ j.val := by
    intro j
    unfold fw
    rw [star_pow, star_zeta, inv_pow, hx, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_neg, ← zpow_add₀ (zeta_ne d), ← zpow_mul]
    congr 1
    push_cast
    ring
  simp only [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => x ^ j) d]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hx, sub_self, zpow_zero]
    simp
  · rw [if_neg hab]
    have hx1 : x ≠ 1 := by
      rw [hx, hzeta, Ne, hz.zpow_eq_one_iff_dvd]
      intro hdvd
      apply hab
      have hlt : ((b.val : ℤ) - a.val).natAbs < (d : ℤ).natAbs := by
        have := a.isLt; have := b.isLt
        omega
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
      exact Fin.ext (by omega)
    rw [geom_sum_eq hx1]
    have hxd : x ^ d = 1 := by
      rw [hx, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzeta, hz.pow_eq_one,
        one_zpow]
    rw [hxd, sub_self, zero_div]

lemma normsq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma parseval {d : ℕ} (hd : 0 < d) (v : Vec d) :
    ∑ j : Fin d, ‖dot (fw j) v‖ ^ 2 = d * vecSq v := by
  have key : ∑ j : Fin d, dot (fw j) v * star (dot (fw j) v) =
      (d : ℂ) * ∑ a, v a * star (v a) := by
    unfold dot
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ b a : Fin d, ∑ j : Fin d, star (fw j a) * v a * (fw j b * star (v b)) =
        v a * star (v b) * (if a = b then (d : ℂ) else 0) := by
      intro b a
      rw [← fw_orth hd a b, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    calc ∑ j : Fin d, ∑ b : Fin d, ∑ a : Fin d, star (fw j a) * v a * (fw j b * star (v b))
        = ∑ b : Fin d, ∑ a : Fin d, ∑ j : Fin d, star (fw j a) * v a * (fw j b * star (v b)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
      _ = ∑ b : Fin d, ∑ a : Fin d, v a * star (v b) * (if a = b then (d : ℂ) else 0) := by
          simp only [h1]
      _ = ∑ b : Fin d, (d : ℂ) * (v b * star (v b)) := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_eq_single b (fun a _ ha => by rw [if_neg ha, mul_zero]) (by simp)]
          rw [if_pos rfl]
          ring
  unfold vecSq
  simp only [normsq_re]
  rw [← Complex.re_sum, key, ← Complex.re_sum]
  simp

/-- The sesquilinear form `u* H v`. -/
noncomputable def bil {d : ℕ} (H : Op d) (u v : Vec d) : ℂ := ∑ a, ∑ b, star (u a) * H a b * v b

lemma bil_eq_dot {d : ℕ} (H : Op d) (u v : Vec d) : bil H u v = dot u (H.mulVec v) := by
  unfold bil dot Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  ring

lemma bil_herm {d : ℕ} (H : Op d) (hH : H.IsHermitian) (u v : Vec d) :
    bil H u v = star (bil H v u) := by
  unfold bil
  rw [star_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [star_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [star_mul', star_mul', star_star, hH.apply a b]
  ring

lemma bil_bound {d : ℕ} (H : Op d) (γ : ℝ) (hent : ∀ a b, ‖H a b‖ ≤ γ) (u v : Vec d) :
    ‖bil H u v‖ ≤ γ * (∑ a, ‖u a‖) * (∑ b, ‖v b‖) := by
  unfold bil
  calc ‖∑ a, ∑ b, star (u a) * H a b * v b‖ ≤ ∑ a, ∑ b, ‖star (u a) * H a b * v b‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a, ∑ b, γ * (‖u a‖ * ‖v b‖) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        rw [norm_mul, norm_mul, norm_star]
        have := hent a b
        have h1 := norm_nonneg (u a)
        have h2 := norm_nonneg (v b)
        calc ‖u a‖ * ‖H a b‖ * ‖v b‖ = ‖H a b‖ * (‖u a‖ * ‖v b‖) := by ring
          _ ≤ γ * (‖u a‖ * ‖v b‖) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = γ * (∑ a, ‖u a‖) * (∑ b, ‖v b‖) := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]

lemma sum_norm_sq_le {d : ℕ} (v : Vec d) : (∑ a, ‖v a‖) ^ 2 ≤ d * vecSq v := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun a => ‖v a‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at this
  unfold vecSq
  linarith

lemma dot_cs {d : ℕ} (u v : Vec d) : ‖dot u v‖ ^ 2 ≤ vecSq u * vecSq v := by
  have h1 : ‖dot u v‖ ≤ ∑ a, ‖u a‖ * ‖v a‖ := by
    unfold dot
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro a _
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖u a‖) (fun a => ‖v a‖)
  unfold vecSq
  calc ‖dot u v‖ ^ 2 ≤ (∑ a, ‖u a‖ * ‖v a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma count_le {d : ℕ} (f : Fin d → ℝ) (hf : ∀ j, 0 ≤ f j) (τ : ℝ) (hτ : 0 < τ) :
    ((Finset.univ.filter (fun j => τ < f j)).card : ℝ) * τ ≤ ∑ j, f j := by
  calc ((Finset.univ.filter (fun j => τ < f j)).card : ℝ) * τ
      = ∑ j ∈ Finset.univ.filter (fun j => τ < f j), τ := by simp
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j => τ < f j), f j := by
        apply Finset.sum_le_sum; intro j hj
        simp only [Finset.mem_filter] at hj
        exact hj.2.le
    _ ≤ ∑ j, f j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => hf j)

lemma vecSq_fw {d : ℕ} (j : Fin d) : vecSq (fw j) = d := by
  unfold vecSq
  simp [fw_norm]

lemma vecSq_mulVec {d : ℕ} (H : Op d) (γ : ℝ) (hent : ∀ a b, ‖H a b‖ ≤ γ) (v : Vec d) :
    vecSq (H.mulVec v) ≤ d * (γ * ∑ b, ‖v b‖) ^ 2 := by
  unfold vecSq
  have : ∀ a, ‖H.mulVec v a‖ ^ 2 ≤ (γ * ∑ b, ‖v b‖) ^ 2 := by
    intro a
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold Matrix.mulVec dotProduct
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hent a b) (norm_nonneg _)
  calc ∑ a, ‖H.mulVec v a‖ ^ 2 ≤ ∑ _a : Fin d, (γ * ∑ b, ‖v b‖) ^ 2 := Finset.sum_le_sum fun a _ => this a
    _ = d * (γ * ∑ b, ‖v b‖) ^ 2 := by simp

lemma sum_vecSq_mulVec_fw {d : ℕ} (hd : 0 < d) (H : Op d) (γ : ℝ) (hent : ∀ a b, ‖H a b‖ ≤ γ) :
    ∑ j : Fin d, vecSq (H.mulVec (fw j)) ≤ d ^ 3 * γ ^ 2 := by
  have hrow : ∀ (a : Fin d) (j : Fin d), ‖H.mulVec (fw j) a‖ ^ 2 =
      ‖dot (fw j) (fun b => star (H a b))‖ ^ 2 := by
    intro a j
    have : H.mulVec (fw j) a = star (dot (fw j) (fun b => star (H a b))) := by
      unfold Matrix.mulVec dotProduct dot
      rw [star_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [star_mul', star_star, star_star, mul_comm]
    rw [this, norm_star]
  unfold vecSq
  rw [Finset.sum_comm]
  calc ∑ a, ∑ j : Fin d, ‖H.mulVec (fw j) a‖ ^ 2
      = ∑ a, (d * vecSq (fun b => star (H a b))) := by
        apply Finset.sum_congr rfl; intro a _
        simp only [hrow]
        exact parseval hd _
    _ ≤ ∑ _a : Fin d, (d * (d * γ ^ 2)) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        unfold vecSq
        calc ∑ b, ‖star (H a b)‖ ^ 2 ≤ ∑ _b : Fin d, γ ^ 2 := by
              apply Finset.sum_le_sum; intro b _
              rw [norm_star]
              exact pow_le_pow_left₀ (norm_nonneg _) (hent a b) 2
          _ = d * γ ^ 2 := by simp
    _ = d ^ 3 * γ ^ 2 := by simp; ring

lemma normsq_add_smul {u v : ℂ} (c : ℝ) :
    ‖u + (c : ℂ) * v‖ ^ 2 = ‖u‖ ^ 2 + 2 * c * (star u * v).re + c ^ 2 * ‖v‖ ^ 2 := by
  rw [normsq_re, normsq_re u, normsq_re v]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.add_im, Complex.mul_im]
  ring

lemma sqrt_add_le (a b : ℝ) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b) ≤ |a| + Real.sqrt b := by
  rw [Real.sqrt_le_left]
  · have h1 : 0 ≤ |a| * Real.sqrt b := by positivity
    have h2 : (|a| + Real.sqrt b) ^ 2 = a ^ 2 + 2 * (|a| * Real.sqrt b) + b := by
      rw [add_sq, sq_abs, Real.sq_sqrt hb]; ring
    rw [h2]; linarith
  · positivity

lemma trunc_part {d : ℕ} (hd : 0 < d) (H : Op d) (γ σ : ℝ) (hγ : 0 < γ)
    (hent : ∀ a b, ‖H a b‖ ≤ γ) (hσ1 : 1 ≤ σ) (x : Vec d) (hx : vecSq x = d) :
    ∃ xS : Vec d, vecSq xS ≤ d ∧ (∀ a, ‖xS a‖ ≤ σ) ∧ (∑ a, ‖xS a‖ ≤ d) ∧
      (bil H x x).re - 3 * γ * (d : ℝ) ^ 2 / σ ≤ (bil H xS xS).re := by
  classical
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hσpos : 0 < σ := by linarith
  set xS : Vec d := fun a => if ‖x a‖ ≤ σ then x a else 0 with hxS
  set xL : Vec d := fun a => if ‖x a‖ ≤ σ then 0 else x a with hxL
  have hsplit : x = xS + xL := by
    funext a; simp only [hxS, hxL, Pi.add_apply]; split_ifs <;> simp
  -- norm sums
  have hsumx : ∑ a, ‖x a‖ ≤ d := by
    have h := sum_norm_sq_le x
    rw [hx] at h
    have h0 : 0 ≤ ∑ a, ‖x a‖ := Finset.sum_nonneg fun a _ => norm_nonneg _
    have h' : (∑ a, ‖x a‖) ^ 2 ≤ (d : ℝ) ^ 2 := by rw [sq (d : ℝ)]; exact h
    exact (pow_le_pow_iff_left₀ h0 hdpos.le two_ne_zero).mp h'
  have hSle : ∀ a, ‖xS a‖ ≤ ‖x a‖ := by
    intro a; simp only [hxS]; split_ifs <;> simp
  have hSσ : ∀ a, ‖xS a‖ ≤ σ := by
    intro a; simp only [hxS]; split_ifs with h
    · exact h
    · simp; linarith
  have hsumS : ∑ a, ‖xS a‖ ≤ d := le_trans (Finset.sum_le_sum fun a _ => hSle a) hsumx
  have hsumL : ∑ a, ‖xL a‖ ≤ d / σ := by
    have h1 : ∀ a, ‖xL a‖ ≤ ‖x a‖ ^ 2 / σ := by
      intro a
      simp only [hxL]
      split_ifs with h
      · simp; positivity
      · push_neg at h
        rw [le_div_iff₀ hσpos, sq]
        exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
    calc ∑ a, ‖xL a‖ ≤ ∑ a, ‖x a‖ ^ 2 / σ := Finset.sum_le_sum fun a _ => h1 a
      _ = vecSq x / σ := by unfold vecSq; rw [Finset.sum_div]
      _ = d / σ := by rw [hx]
  have hvecS : vecSq xS ≤ d := by
    rw [← hx]
    unfold vecSq
    exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hSle a) 2
  have hvecS0 : 0 ≤ vecSq xS := by unfold vecSq; positivity
  -- truncation
  have hexp : bil H x x = bil H xS xS + bil H xS xL + bil H xL xS + bil H xL xL := by
    rw [hsplit]
    unfold bil
    simp only [Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have hT : (bil H x x).re - 3 * γ * (d : ℝ) ^ 2 / σ ≤ (bil H xS xS).re := by
    have e1 := bil_bound H γ hent xS xL
    have e2 := bil_bound H γ hent xL xS
    have e3 := bil_bound H γ hent xL xL
    have r1 := Complex.re_le_norm (bil H xS xL)
    have r2 := Complex.re_le_norm (bil H xL xS)
    have r3 := Complex.re_le_norm (bil H xL xL)
    have hre : (bil H x x).re = (bil H xS xS).re + (bil H xS xL).re + (bil H xL xS).re +
        (bil H xL xL).re := by rw [hexp]; simp only [Complex.add_re]
    have hL0 : 0 ≤ ∑ a, ‖xL a‖ := Finset.sum_nonneg fun a _ => norm_nonneg _
    have hS0 : 0 ≤ ∑ a, ‖xS a‖ := Finset.sum_nonneg fun a _ => norm_nonneg _
    have b1 : γ * (∑ a, ‖xS a‖) * (∑ a, ‖xL a‖) ≤ γ * d * (d / σ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hsumS hγ.le) hsumL hL0 (by positivity)
    have b2 : γ * (∑ a, ‖xL a‖) * (∑ a, ‖xS a‖) ≤ γ * (d / σ) * d := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hsumL hγ.le) hsumS hS0 (by positivity)
    have hdσ : d / σ ≤ (d : ℝ) := div_le_self hdpos.le hσ1
    have b3 : γ * (∑ a, ‖xL a‖) * (∑ a, ‖xL a‖) ≤ γ * (d / σ) * d := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hsumL hγ.le) (le_trans hsumL hdσ) hL0 (by positivity)
    have heq : γ * d * (d / σ) = γ * (d : ℝ) ^ 2 / σ := by ring
    have heq2 : γ * (d / σ) * d = γ * (d : ℝ) ^ 2 / σ := by ring
    have s1 : ‖bil H xS xL‖ ≤ γ * (d : ℝ) ^ 2 / σ := le_trans e1 (le_trans b1 heq.le)
    have s2 : ‖bil H xL xS‖ ≤ γ * (d : ℝ) ^ 2 / σ := le_trans e2 (le_trans b2 heq2.le)
    have s3 : ‖bil H xL xL‖ ≤ γ * (d : ℝ) ^ 2 / σ := le_trans e3 (le_trans b3 heq2.le)
    have h3 : 3 * γ * (d : ℝ) ^ 2 / σ = γ * (d : ℝ) ^ 2 / σ + γ * (d : ℝ) ^ 2 / σ +
        γ * (d : ℝ) ^ 2 / σ := by ring
    rw [h3, hre]
    linarith
  exact ⟨xS, hvecS, hSσ, hsumS, hT⟩

lemma select_good {d : ℕ} (hd : 0 < d) (H : Op d) (γ : ℝ) (hγ : 0 < γ)
    (hent : ∀ a b, ‖H a b‖ ≤ γ) (xS : Vec d) (hvecS : vecSq xS ≤ d) (hsumS : ∑ a, ‖xS a‖ ≤ d) :
    ∃ j : Fin d, ‖bil H (fw j) (fw j)‖ ≤ 4 * γ * d * Real.sqrt d ∧
      ‖bil H (fw j) xS‖ ≤ 2 * γ * d * Real.sqrt d ∧ ‖dot (fw j) xS‖ ≤ 2 * Real.sqrt d := by
  classical
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  -- Fourier selection
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
  have hsqpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  set f1 : Fin d → ℝ := fun j => ‖bil H (fw j) (fw j)‖ ^ 2 with hf1
  set f2 : Fin d → ℝ := fun j => ‖bil H (fw j) xS‖ ^ 2 with hf2
  set f3 : Fin d → ℝ := fun j => ‖dot (fw j) xS‖ ^ 2 with hf3
  have hs1 : ∑ j, f1 j ≤ (d : ℝ) ^ 4 * γ ^ 2 := by
    have hb : ∀ j, f1 j ≤ d * vecSq (H.mulVec (fw j)) := by
      intro j
      simp only [hf1]
      rw [bil_eq_dot]
      have := dot_cs (fw j) (H.mulVec (fw j))
      rwa [vecSq_fw] at this
    calc ∑ j, f1 j ≤ ∑ j, (d : ℝ) * vecSq (H.mulVec (fw j)) := Finset.sum_le_sum fun j _ => hb j
      _ = d * ∑ j, vecSq (H.mulVec (fw j)) := by rw [Finset.mul_sum]
      _ ≤ d * (d ^ 3 * γ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_vecSq_mulVec_fw hd H γ hent) hdpos.le
      _ = (d : ℝ) ^ 4 * γ ^ 2 := by ring
  have hs2 : ∑ j, f2 j ≤ (d : ℝ) ^ 4 * γ ^ 2 := by
    have e : ∑ j, f2 j = d * vecSq (H.mulVec xS) := by
      simp only [hf2, bil_eq_dot]
      exact parseval hd _
    rw [e]
    have hv := vecSq_mulVec H γ hent xS
    have hg : (γ * ∑ b, ‖xS b‖) ^ 2 ≤ (γ * d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsumS hγ.le) 2
    calc (d : ℝ) * vecSq (H.mulVec xS) ≤ d * (d * (γ * ∑ b, ‖xS b‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hv hdpos.le
      _ ≤ d * (d * (γ * d) ^ 2) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hdpos.le) hdpos.le
      _ = (d : ℝ) ^ 4 * γ ^ 2 := by ring
  have hs3 : ∑ j, f3 j ≤ (d : ℝ) ^ 2 := by
    have e : ∑ j, f3 j = d * vecSq xS := parseval hd _
    rw [e, sq]
    exact mul_le_mul_of_nonneg_left hvecS hdpos.le
  have hτ1 : (0 : ℝ) < 16 * γ ^ 2 * d ^ 3 := by positivity
  have hτ2 : (0 : ℝ) < 4 * γ ^ 2 * d ^ 3 := by positivity
  have hτ3 : (0 : ℝ) < 4 * d := by positivity
  have hc1 := count_le f1 (fun j => by positivity) _ hτ1
  have hc2 := count_le f2 (fun j => by positivity) _ hτ2
  have hc3 := count_le f3 (fun j => by positivity) _ hτ3
  set B1 := Finset.univ.filter (fun j => 16 * γ ^ 2 * (d : ℝ) ^ 3 < f1 j) with hB1
  set B2 := Finset.univ.filter (fun j => 4 * γ ^ 2 * (d : ℝ) ^ 3 < f2 j) with hB2
  set B3 := Finset.univ.filter (fun j => 4 * (d : ℝ) < f3 j) with hB3
  have hk1 : (B1.card : ℝ) ≤ d / 16 := by
    rw [le_div_iff₀ (by norm_num)]
    have h0 : (B1.card : ℝ) * (16 * γ ^ 2 * d ^ 3) ≤ (d : ℝ) ^ 4 * γ ^ 2 := le_trans hc1 hs1
    have h1 : (B1.card : ℝ) * 16 * (γ ^ 2 * d ^ 3) ≤ d * (γ ^ 2 * d ^ 3) := by
      have e1 : (B1.card : ℝ) * 16 * (γ ^ 2 * d ^ 3) = (B1.card : ℝ) * (16 * γ ^ 2 * d ^ 3) := by ring
      have e2 : (d : ℝ) * (γ ^ 2 * d ^ 3) = (d : ℝ) ^ 4 * γ ^ 2 := by ring
      rw [e1, e2]; exact h0
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hk2 : (B2.card : ℝ) ≤ d / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    have h0 : (B2.card : ℝ) * (4 * γ ^ 2 * d ^ 3) ≤ (d : ℝ) ^ 4 * γ ^ 2 := le_trans hc2 hs2
    have h1 : (B2.card : ℝ) * 4 * (γ ^ 2 * d ^ 3) ≤ d * (γ ^ 2 * d ^ 3) := by
      have e1 : (B2.card : ℝ) * 4 * (γ ^ 2 * d ^ 3) = (B2.card : ℝ) * (4 * γ ^ 2 * d ^ 3) := by ring
      have e2 : (d : ℝ) * (γ ^ 2 * d ^ 3) = (d : ℝ) ^ 4 * γ ^ 2 := by ring
      rw [e1, e2]; exact h0
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hk3 : (B3.card : ℝ) ≤ d / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    have h0 : (B3.card : ℝ) * (4 * d) ≤ (d : ℝ) ^ 2 := le_trans hc3 hs3
    have h1 : (B3.card : ℝ) * 4 * d ≤ d * d := by
      have e1 : (B3.card : ℝ) * 4 * d = (B3.card : ℝ) * (4 * d) := by ring
      rw [e1, ← sq]; exact h0
    exact le_of_mul_le_mul_right h1 hdpos
  obtain ⟨j, hj⟩ : ∃ j, j ∉ B1 ∧ j ∉ B2 ∧ j ∉ B3 := by
    by_contra hno
    push_neg at hno
    have hsub : (Finset.univ : Finset (Fin d)) ⊆ B1 ∪ B2 ∪ B3 := by
      intro j _
      by_cases h1 : j ∈ B1
      · simp [h1]
      · by_cases h2 : j ∈ B2
        · simp [h2]
        · simp [hno j h1 h2]
    have hcard := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (B1 ∪ B2) B3
    have hu2 := Finset.card_union_le B1 B2
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have : (d : ℝ) ≤ B1.card + B2.card + B3.card := by exact_mod_cast (by omega)
    linarith
  obtain ⟨hj1, hj2, hj3⟩ := hj
  simp only [hB1, hB2, hB3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj1 hj2 hj3
  -- the three good bounds
  have hg1 : ‖bil H (fw j) (fw j)‖ ≤ 4 * γ * d * Real.sqrt d := by
    have e : 16 * γ ^ 2 * (d : ℝ) ^ 3 = (4 * γ * d * Real.sqrt d) ^ 2 := by
      rw [mul_pow, hsq]; ring
    rw [e] at hj1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hj1
  have hg2 : ‖bil H (fw j) xS‖ ≤ 2 * γ * d * Real.sqrt d := by
    have e : 4 * γ ^ 2 * (d : ℝ) ^ 3 = (2 * γ * d * Real.sqrt d) ^ 2 := by
      rw [mul_pow, hsq]; ring
    rw [e] at hj2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hj2
  have hg3 : ‖dot (fw j) xS‖ ≤ 2 * Real.sqrt d := by
    have e : 4 * (d : ℝ) = (2 * Real.sqrt d) ^ 2 := by rw [mul_pow, hsq]; ring
    rw [e] at hj3
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hj3
  exact ⟨j, hg1, hg2, hg3⟩

lemma refill {d : ℕ} (hd : 0 < d) (H : Op d) (hH : H.IsHermitian) (γ σ : ℝ) (hγ : 0 < γ)
    (hσ1 : 1 ≤ σ) (hd64 : (64 : ℝ) ≤ d) (xS : Vec d) (hvecS : vecSq xS ≤ d)
    (hSσ : ∀ a, ‖xS a‖ ≤ σ) (j : Fin d)
    (hg1 : ‖bil H (fw j) (fw j)‖ ≤ 4 * γ * d * Real.sqrt d)
    (hg2 : ‖bil H (fw j) xS‖ ≤ 2 * γ * d * Real.sqrt d)
    (hg3 : ‖dot (fw j) xS‖ ≤ 2 * Real.sqrt d) :
    ∃ x' : Vec d, vecSq x' = d ∧ AmplitudeBound (Real.sqrt 2 * (σ + 1)) x' ∧
      (bil H xS xS).re - 15 * (γ * d * Real.sqrt d) ≤ (bil H x' x').re := by
  classical
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hvecS0 : 0 ≤ vecSq xS := by unfold vecSq; positivity
  set w := fw j with hw
  -- the filling coefficient
  have hdotS : dot xS w = star (dot w xS) := by
    unfold dot
    rw [star_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [star_mul', star_star, mul_comm]
  set β : ℝ := (dot xS w).re with hβ
  have hβb : |β| ≤ 2 * Real.sqrt d := by
    have h1 := Complex.abs_re_le_norm (dot xS w)
    have h2 : ‖dot xS w‖ = ‖dot w xS‖ := by rw [hdotS, norm_star]
    rw [hβ]
    linarith
  set r : ℝ := d - vecSq xS with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hrd : r ≤ d := by rw [hr]; linarith
  have hrd0 : 0 ≤ r * d := mul_nonneg hr0 hdpos.le
  set R : ℝ := Real.sqrt (β ^ 2 + r * d) with hR
  have hR2 : R ^ 2 = β ^ 2 + r * d := Real.sq_sqrt (by positivity)
  have hRβ : |β| ≤ R := by
    rw [hR, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  set c : ℝ := (-β + R) / d with hc
  have hcd : c * d = -β + R := by rw [hc]; field_simp
  have hc0 : 0 ≤ c := by
    rw [hc]; apply div_nonneg _ hdpos.le
    have := neg_abs_le β
    linarith [le_abs_self β]
  have hcq : d * c ^ 2 + 2 * β * c = r := by
    have : (d : ℝ) * (d * c ^ 2 + 2 * β * c) = d * r := by
      have e : (d : ℝ) * (d * c ^ 2 + 2 * β * c) = (c * d) ^ 2 + 2 * β * (c * d) := by ring
      rw [e, hcd]
      have e2 : (-β + R) ^ 2 + 2 * β * (-β + R) = R ^ 2 - β ^ 2 := by ring
      rw [e2, hR2]
      ring
    have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
    exact mul_left_cancel₀ hd0 this
  have hsd8 : 8 ≤ Real.sqrt d := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hd64
  have hc32 : c ≤ 3 / 2 := by
    have h1 : R ≤ |β| + Real.sqrt (r * d) := sqrt_add_le β (r * d) hrd0
    have h2 : Real.sqrt (r * d) ≤ d := by
      calc Real.sqrt (r * d) ≤ Real.sqrt ((d : ℝ) * d) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrd hdpos.le)
        _ = d := Real.sqrt_mul_self hdpos.le
    have h3 : c * d ≤ 4 * Real.sqrt d + d := by
      rw [hcd]; linarith [neg_abs_le β]
    have h4 : 4 * Real.sqrt d ≤ d / 2 := by
      have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdpos.le
      have := mul_le_mul_of_nonneg_right hsd8 hsqpos.le
      linarith
    have h5 : c * d ≤ 3 / 2 * d := by linarith
    exact le_of_mul_le_mul_right h5 hdpos
  -- the new vector
  set x' : Vec d := fun a => xS a + (c : ℂ) * w a with hx'
  refine ⟨x', ?_, ?_, ?_⟩
  · -- norm
    have hw1 : ∀ a, ‖w a‖ = 1 := fun a => fw_norm j a
    have e : vecSq x' = vecSq xS + 2 * c * β + c ^ 2 * d := by
      calc vecSq x' = ∑ a, (‖xS a‖ ^ 2 + 2 * c * (star (xS a) * w a).re + c ^ 2 * ‖w a‖ ^ 2) := by
            unfold vecSq
            apply Finset.sum_congr rfl; intro a _
            exact normsq_add_smul c
        _ = vecSq xS + 2 * c * ∑ a, (star (xS a) * w a).re + c ^ 2 * ∑ a, ‖w a‖ ^ 2 := by
            unfold vecSq
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = vecSq xS + 2 * c * β + c ^ 2 * d := by
            rw [hβ]
            unfold dot
            rw [Complex.re_sum]
            simp [hw1]
    rw [e]
    linarith
  · -- amplitude
    intro a
    have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc ‖x' a‖ ≤ ‖xS a‖ + ‖(c : ℂ) * w a‖ := norm_add_le _ _
      _ = ‖xS a‖ + c := by
          rw [norm_mul, fw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
      _ ≤ σ + 3 / 2 := by linarith [hSσ a]
      _ ≤ Real.sqrt 2 * (σ + 1) := by
          have := mul_le_mul_of_nonneg_right hs2 (show (0 : ℝ) ≤ σ + 1 by linarith)
          linarith
  · -- quadratic form
    have hexp2 : bil H x' x' = bil H xS xS + (c : ℂ) * bil H xS w + (c : ℂ) * bil H w xS +
        (c : ℂ) ^ 2 * bil H w w := by
      unfold bil
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      simp only [hx', star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    have hSw : ‖bil H xS w‖ ≤ 2 * γ * d * Real.sqrt d := by
      rw [bil_herm H hH xS w, norm_star]; exact hg2
    have hneg : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
      have h := Complex.abs_re_le_norm z
      linarith [neg_abs_le z.re]
    have hre1 : -(c * ‖bil H xS w‖) ≤ ((c : ℂ) * bil H xS w).re := by
      rw [Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left (hneg (bil H xS w)) hc0
      linarith
    have hre2 : -(c * ‖bil H w xS‖) ≤ ((c : ℂ) * bil H w xS).re := by
      rw [Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left (hneg (bil H w xS)) hc0
      linarith
    have hre3 : -(c ^ 2 * ‖bil H w w‖) ≤ ((c : ℂ) ^ 2 * bil H w w).re := by
      rw [show (c : ℂ) ^ 2 = ((c ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left (hneg (bil H w w)) (sq_nonneg c)
      linarith
    have hX : 0 ≤ γ * d * Real.sqrt d := by positivity
    have hb1 : c * ‖bil H xS w‖ ≤ 3 * (γ * d * Real.sqrt d) := by
      calc c * ‖bil H xS w‖ ≤ (3 / 2) * (2 * γ * d * Real.sqrt d) :=
            mul_le_mul hc32 hSw (norm_nonneg _) (by norm_num)
        _ = 3 * (γ * d * Real.sqrt d) := by ring
    have hb2 : c * ‖bil H w xS‖ ≤ 3 * (γ * d * Real.sqrt d) := by
      calc c * ‖bil H w xS‖ ≤ (3 / 2) * (2 * γ * d * Real.sqrt d) :=
            mul_le_mul hc32 hg2 (norm_nonneg _) (by norm_num)
        _ = 3 * (γ * d * Real.sqrt d) := by ring
    have hc2 : c ^ 2 ≤ 9 / 4 := by
      have := pow_le_pow_left₀ hc0 hc32 2
      norm_num at this ⊢
      linarith
    have hb3 : c ^ 2 * ‖bil H w w‖ ≤ 9 * (γ * d * Real.sqrt d) := by
      calc c ^ 2 * ‖bil H w w‖ ≤ (9 / 4) * (4 * γ * d * Real.sqrt d) :=
            mul_le_mul hc2 hg1 (norm_nonneg _) (by norm_num)
        _ = 9 * (γ * d * Real.sqrt d) := by ring
    have hquad : (bil H xS xS).re - 15 * (γ * d * Real.sqrt d) ≤ (bil H x' x').re := by
      rw [hexp2]
      simp only [Complex.add_re]
      linarith
    exact hquad

lemma fill {d : ℕ} (hd : 0 < d) (H : Op d) (hH : H.IsHermitian) (γ σ η : ℝ) (hγ : 0 < γ)
    (hη : 0 < η) (hent : ∀ a b, ‖H a b‖ ≤ γ) (hσ1 : 1 ≤ σ) (hσγ : 12 * γ / η ≤ σ)
    (hd64 : (64 : ℝ) ≤ d) (hdγ : 3600 * γ ^ 2 / η ^ 2 ≤ d) (x : Vec d) (hx : vecSq x = d) :
    ∃ x' : Vec d, vecSq x' = d ∧ AmplitudeBound (Real.sqrt 2 * (σ + 1)) x' ∧
      (bil H x x).re - η / 2 * (d : ℝ) ^ 2 ≤ (bil H x' x').re := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hσpos : 0 < σ := by linarith
  obtain ⟨xS, hvecS, hSσ, hsumS, hT⟩ := trunc_part hd H γ σ hγ hent hσ1 x hx
  obtain ⟨j, hg1, hg2, hg3⟩ := select_good hd H γ hγ hent xS hvecS hsumS
  obtain ⟨x', hn, ha, hquad⟩ := refill hd H hH γ σ hγ hσ1 hd64 xS hvecS hSσ j hg1 hg2 hg3
  refine ⟨x', hn, ha, ?_⟩
  -- parameter inequalities
  have hp1 : 3 * γ * (d : ℝ) ^ 2 / σ ≤ η / 4 * (d : ℝ) ^ 2 := by
    have h1 : 12 * γ ≤ η * σ := by
      have := (div_le_iff₀ hη).mp hσγ
      linarith
    rw [div_le_iff₀ hσpos]
    have hd2 : 0 ≤ (d : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right h1 hd2
    linarith only [this]
  have hp2 : 15 * (γ * d * Real.sqrt d) ≤ η / 4 * (d : ℝ) ^ 2 := by
    have h1 : 60 * γ / η ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by positivity) hdpos.le]
      rw [div_pow]
      have : (60 : ℝ) ^ 2 * γ ^ 2 / η ^ 2 = 3600 * γ ^ 2 / η ^ 2 := by norm_num
      rw [mul_pow, this]
      exact hdγ
    have h2 : 60 * γ ≤ η * Real.sqrt d := by
      have := (div_le_iff₀ hη).mp h1
      linarith
    have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdpos.le
    have h3 : 15 * (γ * d * Real.sqrt d) = (60 * γ) * (d * Real.sqrt d) / 4 := by ring
    have h4 : η / 4 * (d : ℝ) ^ 2 = (η * Real.sqrt d) * (d * Real.sqrt d) / 4 := by
      rw [show (d : ℝ) ^ 2 = d * (Real.sqrt d * Real.sqrt d) by rw [hsd]; ring]
      ring
    rw [h3, h4]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith only [hT, hquad, hp1, hp2]


lemma coord_le {d : ℕ} (x : Vec d) (hx : vecSq x = d) (i : Fin d) : ‖x i‖ ≤ Real.sqrt d := by
  apply Real.le_sqrt_of_sq_le
  rw [← hx]
  unfold vecSq
  exact Finset.single_le_sum (f := fun a => ‖x a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ i)

lemma Q_bound {d : ℕ} (M : Bip d) : ∃ B : ℝ, ∀ x y : Vec d, vecSq x = d → vecSq y = d →
    Q M x y ≤ B := by
  refine ⟨(∑ i, ∑ j, (d : ℝ) * ‖M i j‖ * d) / (d : ℝ) ^ 2, ?_⟩
  intro x y hx hy
  unfold Q
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold productValue
  have ht : ∀ i, ‖tensorVec x y i‖ ≤ d := by
    intro i
    unfold tensorVec
    rw [norm_mul]
    have h1 := coord_le x hx i.1
    have h2 := coord_le y hy i.2
    calc ‖x i.1‖ * ‖y i.2‖ ≤ Real.sqrt d * Real.sqrt d :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (∑ i, ∑ j, star (tensorVec x y i) * M i j * tensorVec x y j).re
      ≤ ‖∑ i, ∑ j, star (tensorVec x y i) * M i j * tensorVec x y j‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖star (tensorVec x y i) * M i j * tensorVec x y j‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (d : ℝ) * ‖M i j‖ * d := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [norm_mul, norm_mul, norm_star]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)) (ht j) (norm_nonneg _)
          (by positivity)


section Main

variable {d : ℕ}

/-- The matrix `M_y` with `x* M_y x = (x ⊗ y)* M (x ⊗ y)`. -/
noncomputable def MY (M : Bip d) (y : Vec d) : Op d :=
  fun a b => ∑ c, ∑ e, star (y c) * M (a, c) (b, e) * y e

/-- The matrix `M^x` with `y* M^x y = (x ⊗ y)* M (x ⊗ y)`. -/
noncomputable def MX (M : Bip d) (x : Vec d) : Op d :=
  fun c e => ∑ a, ∑ b, star (x a) * M (a, c) (b, e) * x b

lemma pv_MY (M : Bip d) (x y : Vec d) : productValue M x y = (bil (MY M y) x x).re := by
  unfold productValue bil MY tensorVec
  congr 1
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro e _
  rw [star_mul']
  ring

lemma pv_MX (M : Bip d) (x y : Vec d) : productValue M x y = (bil (MX M x) y y).re := by
  unfold productValue bil MX tensorVec
  congr 1
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  conv_lhs => rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [star_mul']
  ring

lemma MY_herm (M : Bip d) (hM : M.IsHermitian) (y : Vec d) : (MY M y).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold MY
  rw [star_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [star_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [star_mul', star_mul', star_star, hM.apply (a, c) (b, e)]
  ring

lemma MX_herm (M : Bip d) (hM : M.IsHermitian) (x : Vec d) : (MX M x).IsHermitian := by
  ext c e
  rw [Matrix.conjTranspose_apply]
  unfold MX
  rw [star_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [star_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [star_mul', star_mul', star_star, hM.apply (a, c) (b, e)]
  ring

lemma ent_bound_aux (y : Vec d) (hy : vecSq y = d) (γ : ℝ) (hγ : 0 ≤ γ) (f : Fin d → Fin d → ℂ)
    (hf : ∀ c e, ‖f c e‖ ≤ γ / (d : ℝ) ^ 2) (hd : 0 < d) :
    ‖∑ c, ∑ e, star (y c) * f c e * y e‖ ≤ γ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := sum_norm_sq_le y
  rw [hy] at hs
  calc ‖∑ c, ∑ e, star (y c) * f c e * y e‖ ≤ ∑ c, ∑ e, ‖star (y c) * f c e * y e‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => norm_sum_le _ _)
    _ ≤ ∑ c, ∑ e, γ / (d : ℝ) ^ 2 * (‖y c‖ * ‖y e‖) := by
        apply Finset.sum_le_sum; intro c _
        apply Finset.sum_le_sum; intro e _
        rw [norm_mul, norm_mul, norm_star]
        calc ‖y c‖ * ‖f c e‖ * ‖y e‖ = ‖f c e‖ * (‖y c‖ * ‖y e‖) := by ring
          _ ≤ γ / (d : ℝ) ^ 2 * (‖y c‖ * ‖y e‖) := mul_le_mul_of_nonneg_right (hf c e) (by positivity)
    _ = γ / (d : ℝ) ^ 2 * (∑ c, ‖y c‖) ^ 2 := by
        rw [sq (∑ c, ‖y c‖), Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]
    _ ≤ γ / (d : ℝ) ^ 2 * (d * d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = γ := by field_simp

end Main

end A8L41


namespace A8L41b

open QuantumSepPoly.Frobenius A8L41

set_option maxHeartbeats 1000000 in
lemma kappa_bound (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η) (hη1 : η < 1) :
    kappaParam γ η ≤ 96 * 625 * 14 ^ 12 * (1 + γ + 1 / η) ^ 30 := by
  set σ := sigmaParam γ η with hσ
  have hσ1 : 1 ≤ σ := le_max_left _ _
  have hσγ : 12 * γ / η ≤ σ := le_max_right _ _
  set B : ℝ := 1 + γ + 1 / η with hB
  have hinvη : 0 < 1 / η := by positivity
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hB0 : 0 < B := by linarith
  have hγB : γ ≤ B := by rw [hB]; linarith
  have hηB : 1 / η ≤ B := by rw [hB]; linarith
  have hσB : σ ≤ 1 + 12 * B ^ 2 := by
    rw [hσ]
    unfold sigmaParam
    apply max_le (le_add_of_nonneg_right (by positivity))
    have : 12 * γ / η = 12 * (γ * (1 / η)) := by ring
    rw [this]
    have h1 := mul_le_mul hγB hηB hinvη.le hB0.le
    have h2 : γ * (1 / η) ≤ B ^ 2 := by rw [sq]; exact h1
    linarith
  set s : ℝ := σ + 1 with hs
  have hs2 : 2 ≤ s := by rw [hs]; linarith
  have hsB : s ≤ 14 * B ^ 2 := by
    rw [hs]
    have : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    linarith
  have hs0 : 0 < s := by linarith
  set t := tParam γ η with ht
  have hγs : 0 ≤ 24 * γ * s ^ 4 / η := by positivity
  have ht0 : 0 < t := by
    rw [ht]; unfold tParam
    split_ifs with h0
    · norm_num
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm h0)
      apply lt_min (by norm_num)
      have : 0 < 24 * γ * (sigmaParam γ η + 1) ^ 4 := by
        have : 0 < sigmaParam γ η + 1 := by linarith
        positivity
      positivity
  have ht12 : t ≤ 1 / 2 := by
    rw [ht]; unfold tParam
    split_ifs
    · exact le_refl _
    · exact min_le_left _ _
  have hinvt : 1 / t ≤ 2 + 24 * γ * s ^ 4 / η := by
    rw [ht]; unfold tParam
    split_ifs with h0
    · norm_num
      positivity
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm h0)
      have hq : 0 < η / (24 * γ * (sigmaParam γ η + 1) ^ 4) := by
        have : 0 < sigmaParam γ η + 1 := by linarith
        positivity
      rcases min_choice (1 / 2 : ℝ) (η / (24 * γ * (sigmaParam γ η + 1) ^ 4)) with h | h
      · rw [h]; norm_num; positivity
      · rw [h, one_div_div]
        rw [← hσ, ← hs]
        linarith
  have hinvt2 : 2 ≤ 1 / t := by
    rw [le_div_iff₀ ht0]; linarith
  have hκ : kappaParam γ η = Real.sqrt 2 * s := rfl
  have hΔ : deltaParam γ η = max (16 / t ^ 2) (96 * γ * s ^ 4 / (η * t ^ 2)) := rfl
  clear_value t s σ B
  -- polynomial bounds
  have hs4 : s ^ 4 ≤ 14 ^ 4 * B ^ 8 := by
    calc s ^ 4 ≤ (14 * B ^ 2) ^ 4 := pow_le_pow_left₀ hs0.le hsB 4
      _ = 14 ^ 4 * B ^ 8 := by ring
  have hT : 1 / t ≤ 25 * 14 ^ 4 * B ^ 10 := by
    have h1 : 24 * γ * s ^ 4 / η = 24 * (γ * s ^ 4 * (1 / η)) := by ring
    have h2 : γ * s ^ 4 * (1 / η) ≤ B * (14 ^ 4 * B ^ 8) * B :=
      mul_le_mul (mul_le_mul hγB hs4 (by positivity) hB0.le) hηB hinvη.le (by positivity)
    have h3 : B * (14 ^ 4 * B ^ 8) * B = 14 ^ 4 * B ^ 10 := by ring
    have h4 : 1 ≤ B ^ 10 := one_le_pow₀ hB1
    have h5 : (2 : ℝ) ≤ 14 ^ 4 * B ^ 10 := by
      calc (2 : ℝ) ≤ 14 ^ 4 * 1 := by norm_num
        _ ≤ 14 ^ 4 * B ^ 10 := mul_le_mul_of_nonneg_left h4 (by norm_num)
    linarith
  have hT2 : (1 / t) ^ 2 ≤ (25 * 14 ^ 4 * B ^ 10) ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
  have hB20 : B ^ 20 ≤ B ^ 30 := pow_le_pow_right₀ hB1 (by norm_num)
  rw [hκ]
  have hs2' : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB2 : B ^ 2 ≤ B ^ 30 := pow_le_pow_right₀ hB1 (by norm_num)
  calc Real.sqrt 2 * s ≤ 2 * (14 * B ^ 2) := mul_le_mul hs2' hsB hs0.le (by norm_num)
    _ = 28 * B ^ 2 := by ring
    _ ≤ 96 * 625 * 14 ^ 12 * B ^ 30 :=
        mul_le_mul (by norm_num) hB2 (by positivity) (by positivity)

set_option maxHeartbeats 1000000 in
lemma delta_bound (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η) (hη1 : η < 1) :
    deltaParam γ η ≤ 96 * 625 * 14 ^ 12 * (1 + γ + 1 / η) ^ 30 := by
  set σ := sigmaParam γ η with hσ
  have hσ1 : 1 ≤ σ := le_max_left _ _
  have hσγ : 12 * γ / η ≤ σ := le_max_right _ _
  set B : ℝ := 1 + γ + 1 / η with hB
  have hinvη : 0 < 1 / η := by positivity
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hB0 : 0 < B := by linarith
  have hγB : γ ≤ B := by rw [hB]; linarith
  have hηB : 1 / η ≤ B := by rw [hB]; linarith
  have hσB : σ ≤ 1 + 12 * B ^ 2 := by
    rw [hσ]
    unfold sigmaParam
    apply max_le (le_add_of_nonneg_right (by positivity))
    have : 12 * γ / η = 12 * (γ * (1 / η)) := by ring
    rw [this]
    have h1 := mul_le_mul hγB hηB hinvη.le hB0.le
    have h2 : γ * (1 / η) ≤ B ^ 2 := by rw [sq]; exact h1
    linarith
  set s : ℝ := σ + 1 with hs
  have hs2 : 2 ≤ s := by rw [hs]; linarith
  have hsB : s ≤ 14 * B ^ 2 := by
    rw [hs]
    have : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    linarith
  have hs0 : 0 < s := by linarith
  set t := tParam γ η with ht
  have hγs : 0 ≤ 24 * γ * s ^ 4 / η := by positivity
  have ht0 : 0 < t := by
    rw [ht]; unfold tParam
    split_ifs with h0
    · norm_num
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm h0)
      apply lt_min (by norm_num)
      have : 0 < 24 * γ * (sigmaParam γ η + 1) ^ 4 := by
        have : 0 < sigmaParam γ η + 1 := by linarith
        positivity
      positivity
  have ht12 : t ≤ 1 / 2 := by
    rw [ht]; unfold tParam
    split_ifs
    · exact le_refl _
    · exact min_le_left _ _
  have hinvt : 1 / t ≤ 2 + 24 * γ * s ^ 4 / η := by
    rw [ht]; unfold tParam
    split_ifs with h0
    · norm_num
      positivity
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm h0)
      have hq : 0 < η / (24 * γ * (sigmaParam γ η + 1) ^ 4) := by
        have : 0 < sigmaParam γ η + 1 := by linarith
        positivity
      rcases min_choice (1 / 2 : ℝ) (η / (24 * γ * (sigmaParam γ η + 1) ^ 4)) with h | h
      · rw [h]; norm_num; positivity
      · rw [h, one_div_div]
        rw [← hσ, ← hs]
        linarith
  have hinvt2 : 2 ≤ 1 / t := by
    rw [le_div_iff₀ ht0]; linarith
  have hκ : kappaParam γ η = Real.sqrt 2 * s := rfl
  have hΔ : deltaParam γ η = max (16 / t ^ 2) (96 * γ * s ^ 4 / (η * t ^ 2)) := rfl
  clear_value t s σ B
  -- polynomial bounds
  have hs4 : s ^ 4 ≤ 14 ^ 4 * B ^ 8 := by
    calc s ^ 4 ≤ (14 * B ^ 2) ^ 4 := pow_le_pow_left₀ hs0.le hsB 4
      _ = 14 ^ 4 * B ^ 8 := by ring
  have hT : 1 / t ≤ 25 * 14 ^ 4 * B ^ 10 := by
    have h1 : 24 * γ * s ^ 4 / η = 24 * (γ * s ^ 4 * (1 / η)) := by ring
    have h2 : γ * s ^ 4 * (1 / η) ≤ B * (14 ^ 4 * B ^ 8) * B :=
      mul_le_mul (mul_le_mul hγB hs4 (by positivity) hB0.le) hηB hinvη.le (by positivity)
    have h3 : B * (14 ^ 4 * B ^ 8) * B = 14 ^ 4 * B ^ 10 := by ring
    have h4 : 1 ≤ B ^ 10 := one_le_pow₀ hB1
    have h5 : (2 : ℝ) ≤ 14 ^ 4 * B ^ 10 := by
      calc (2 : ℝ) ≤ 14 ^ 4 * 1 := by norm_num
        _ ≤ 14 ^ 4 * B ^ 10 := mul_le_mul_of_nonneg_left h4 (by norm_num)
    linarith
  have hT2 : (1 / t) ^ 2 ≤ (25 * 14 ^ 4 * B ^ 10) ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
  have hB20 : B ^ 20 ≤ B ^ 30 := pow_le_pow_right₀ hB1 (by norm_num)
  rw [hΔ]
  apply max_le
  · have e : 16 / t ^ 2 = 16 * (1 / t) ^ 2 := by field_simp
    rw [e]
    calc 16 * (1 / t) ^ 2 ≤ 16 * (25 * 14 ^ 4 * B ^ 10) ^ 2 :=
          mul_le_mul_of_nonneg_left hT2 (by norm_num)
      _ = 16 * 625 * 14 ^ 8 * B ^ 20 := by ring
      _ ≤ 96 * 625 * 14 ^ 12 * B ^ 30 :=
          mul_le_mul (by norm_num) hB20 (by positivity) (by positivity)
  · have e : 96 * γ * s ^ 4 / (η * t ^ 2) = 96 * (γ * s ^ 4 * (1 / η) * (1 / t) ^ 2) := by
      field_simp
    rw [e]
    have h2 : γ * s ^ 4 * (1 / η) ≤ B * (14 ^ 4 * B ^ 8) * B :=
      mul_le_mul (mul_le_mul hγB hs4 (by positivity) hB0.le) hηB hinvη.le (by positivity)
    have h3 : γ * s ^ 4 * (1 / η) * (1 / t) ^ 2 ≤
        (B * (14 ^ 4 * B ^ 8) * B) * (25 * 14 ^ 4 * B ^ 10) ^ 2 :=
      mul_le_mul h2 hT2 (by positivity) (by positivity)
    have h4 : (B * (14 ^ 4 * B ^ 8) * B) * (25 * 14 ^ 4 * B ^ 10) ^ 2 =
        625 * 14 ^ 12 * B ^ 30 := by ring
    rw [h4] at h3
    linarith


set_option maxHeartbeats 1000000 in
lemma dim_conds (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η) (hη1 : η < 1) (hγ0 : γ ≠ 0) (d : ℕ)
    (hΔd : deltaParam γ η ≤ d) : (64 : ℝ) ≤ d ∧ 3600 * γ ^ 2 / η ^ 2 ≤ d := by
  set σ := sigmaParam γ η with hσ
  have hσ1 : 1 ≤ σ := le_max_left _ _
  have hσγ : 12 * γ / η ≤ σ := le_max_right _ _
  set B : ℝ := 1 + γ + 1 / η with hB
  have hinvη : 0 < 1 / η := by positivity
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hB0 : 0 < B := by linarith
  have hγB : γ ≤ B := by rw [hB]; linarith
  have hηB : 1 / η ≤ B := by rw [hB]; linarith
  have hσB : σ ≤ 1 + 12 * B ^ 2 := by
    rw [hσ]
    unfold sigmaParam
    apply max_le (le_add_of_nonneg_right (by positivity))
    have : 12 * γ / η = 12 * (γ * (1 / η)) := by ring
    rw [this]
    have h1 := mul_le_mul hγB hηB hinvη.le hB0.le
    have h2 : γ * (1 / η) ≤ B ^ 2 := by rw [sq]; exact h1
    linarith
  set s : ℝ := σ + 1 with hs
  have hs2 : 2 ≤ s := by rw [hs]; linarith
  have hsB : s ≤ 14 * B ^ 2 := by
    rw [hs]
    have : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    linarith
  have hs0 : 0 < s := by linarith
  set t := tParam γ η with ht
  have hγs : 0 ≤ 24 * γ * s ^ 4 / η := by positivity
  have ht0 : 0 < t := by
    rw [ht]; unfold tParam
    split_ifs with h0
    · norm_num
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm h0)
      apply lt_min (by norm_num)
      have : 0 < 24 * γ * (sigmaParam γ η + 1) ^ 4 := by
        have : 0 < sigmaParam γ η + 1 := by linarith
        positivity
      positivity
  have ht12 : t ≤ 1 / 2 := by
    rw [ht]; unfold tParam
    split_ifs
    · exact le_refl _
    · exact min_le_left _ _
  have hinvt : 1 / t ≤ 2 + 24 * γ * s ^ 4 / η := by
    rw [ht]; unfold tParam
    split_ifs with h0
    · norm_num
      positivity
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm h0)
      have hq : 0 < η / (24 * γ * (sigmaParam γ η + 1) ^ 4) := by
        have : 0 < sigmaParam γ η + 1 := by linarith
        positivity
      rcases min_choice (1 / 2 : ℝ) (η / (24 * γ * (sigmaParam γ η + 1) ^ 4)) with h | h
      · rw [h]; norm_num; positivity
      · rw [h, one_div_div]
        rw [← hσ, ← hs]
        linarith
  have hinvt2 : 2 ≤ 1 / t := by
    rw [le_div_iff₀ ht0]; linarith
  have hκ : kappaParam γ η = Real.sqrt 2 * s := rfl
  have hΔ : deltaParam γ η = max (16 / t ^ 2) (96 * γ * s ^ 4 / (η * t ^ 2)) := rfl
  have hΔ : deltaParam γ η = max (16 / t ^ 2) (96 * γ * s ^ 4 / (η * t ^ 2)) := rfl
  -- dimension conditions
  have hdt : 16 / t ^ 2 ≤ d := le_trans (le_max_left _ _) (hΔ ▸ hΔd)
  have hinv16 : 16 / t ^ 2 = 16 * (1 / t) ^ 2 := by field_simp
  have hd64 : (64 : ℝ) ≤ d := by
    have : (2 : ℝ) ^ 2 ≤ (1 / t) ^ 2 := pow_le_pow_left₀ (by norm_num) hinvt2 2
    linarith
  have hdγ : 3600 * γ ^ 2 / η ^ 2 ≤ d := by
    have h1 : 24 * γ / η ≤ 1 / t := by
      rw [ht]; unfold tParam
      rw [if_neg hγ0]
      have hq : 0 < η / (24 * γ * (sigmaParam γ η + 1) ^ 4) := by
        have : 0 < sigmaParam γ η + 1 := by linarith
        positivity
      have hmin : min (1 / 2 : ℝ) (η / (24 * γ * (sigmaParam γ η + 1) ^ 4)) ≤
          η / (24 * γ * (sigmaParam γ η + 1) ^ 4) := min_le_right _ _
      have hpos : 0 < min (1 / 2 : ℝ) (η / (24 * γ * (sigmaParam γ η + 1) ^ 4)) :=
        lt_min (by norm_num) hq
      calc 24 * γ / η ≤ 24 * γ * (sigmaParam γ η + 1) ^ 4 / η := by
            apply div_le_div_of_nonneg_right _ hη.le
            have : 1 ≤ (sigmaParam γ η + 1) ^ 4 := one_le_pow₀ (by linarith)
            exact le_mul_of_one_le_right (by positivity) this
        _ = 1 / (η / (24 * γ * (sigmaParam γ η + 1) ^ 4)) := by rw [one_div_div]
        _ ≤ 1 / min (1 / 2 : ℝ) (η / (24 * γ * (sigmaParam γ η + 1) ^ 4)) :=
            one_div_le_one_div_of_le hpos hmin
    have h2 : (24 * γ / η) ^ 2 ≤ (1 / t) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 3600 * γ ^ 2 / η ^ 2 ≤ 16 * (24 * γ / η) ^ 2 := by
      rw [div_pow]
      have : 0 ≤ γ ^ 2 / η ^ 2 := by positivity
      have e : 16 * ((24 * γ) ^ 2 / η ^ 2) = 9216 * (γ ^ 2 / η ^ 2) := by ring
      have e2 : 3600 * γ ^ 2 / η ^ 2 = 3600 * (γ ^ 2 / η ^ 2) := by ring
      rw [e, e2]
      linarith
    linarith

  exact ⟨hd64, hdγ⟩

set_option maxHeartbeats 1000000 in
lemma main_ineq (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η) (d : ℕ) (hd : 0 < d)
    (hdims : γ ≠ 0 → (64 : ℝ) ≤ d ∧ 3600 * γ ^ 2 / η ^ 2 ≤ d) (M : Bip d) (hM : FlatInput M γ) :
    sphereValue M ≤ boundedSphereValue M (kappaParam γ η) + η := by
  set σ := sigmaParam γ η with hσ
  have hσ1 : 1 ≤ σ := le_max_left _ _
  have hσγ : 12 * γ / η ≤ σ := le_max_right _ _
  obtain ⟨hMh, htr0, htr1, hmax⟩ := hM
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hent : ∀ i j, ‖M i j‖ ≤ γ / (d : ℝ) ^ 2 := by
    intro i j
    have h1 : ‖M i j‖ ≤ maxEntry M := by
      unfold maxEntry
      apply Finset.le_sup'_of_le _ (Finset.mem_univ (some (i, j)))
      simp
    rw [le_div_iff₀ (by positivity)]
    calc ‖M i j‖ * (d : ℝ) ^ 2 ≤ maxEntry M * (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (d : ℝ) ^ 2 * maxEntry M := mul_comm _ _
      _ ≤ γ := hmax
  set κ := kappaParam γ η with hκdef
  have hκeq : κ = Real.sqrt 2 * (σ + 1) := rfl
  have hs2' : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hκ1 : 1 ≤ κ := by
    rw [hκeq]
    calc (1 : ℝ) ≤ 1 * (σ + 1) := by linarith
      _ ≤ Real.sqrt 2 * (σ + 1) := mul_le_mul_of_nonneg_right hs2' (by linarith)
  have hone : vecSq (fun _ : Fin d => (1 : ℂ)) = d := by unfold vecSq; simp
  have hamp1 : AmplitudeBound κ (fun _ : Fin d => (1 : ℂ)) := fun i => by simp [hκ1]
  obtain ⟨Bq, hBq⟩ := Q_bound M
  have hbdd : BddAbove {v | ∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧
      AmplitudeBound κ x ∧ AmplitudeBound κ y ∧ v = Q M x y} :=
    ⟨Bq, by rintro v ⟨x, y, hx, hy, _, _, rfl⟩; exact hBq x y hx hy⟩
  unfold sphereValue boundedSphereValue
  apply csSup_le
  · exact ⟨_, fun _ => 1, fun _ => 1, hone, hone, rfl⟩
  rintro v ⟨x, y, hx, hy, rfl⟩
  by_cases hγ0 : γ = 0
  · have hM0 : ∀ i j, M i j = 0 := by
      intro i j
      have := hent i j
      rw [hγ0, zero_div] at this
      exact norm_le_zero_iff.mp this
    have hQ0 : ∀ x y : Vec d, Q M x y = 0 := by
      intro x y
      unfold Q productValue
      simp [hM0]
    have h0 : 0 ≤ sSup {v | ∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧
        AmplitudeBound κ x ∧ AmplitudeBound κ y ∧ v = Q M x y} := by
      apply le_csSup_of_le hbdd ⟨fun _ => 1, fun _ => 1, hone, hone, hamp1, hamp1, rfl⟩
      rw [hQ0]
    rw [hQ0]
    linarith
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    obtain ⟨hd64, hdγ⟩ := hdims hγ0
    -- step 1: flatten x
    have hent1 : ∀ a b, ‖MY M y a b‖ ≤ γ := fun a b =>
      ent_bound_aux y hy γ hγ (fun c e => M (a, c) (b, e)) (fun c e => hent _ _) hd
    obtain ⟨x', hx'n, hx'a, hx'q⟩ := fill hd (MY M y) (MY_herm M hMh y) γ σ η hγpos hη hent1
      hσ1 hσγ hd64 hdγ x hx
    -- step 2: flatten y
    have hent2 : ∀ c e, ‖MX M x' c e‖ ≤ γ := fun c e =>
      ent_bound_aux x' hx'n γ hγ (fun a b => M (a, c) (b, e)) (fun a b => hent _ _) hd
    obtain ⟨y', hy'n, hy'a, hy'q⟩ := fill hd (MX M x') (MX_herm M hMh x') γ σ η hγpos hη hent2
      hσ1 hσγ hd64 hdγ y hy
    have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have hQ1 : Q M x y = (bil (MY M y) x x).re / (d : ℝ) ^ 2 := by unfold Q; rw [pv_MY]
    have hQ2 : Q M x' y = (bil (MY M y) x' x').re / (d : ℝ) ^ 2 := by unfold Q; rw [pv_MY]
    have hQ2' : Q M x' y = (bil (MX M x') y y).re / (d : ℝ) ^ 2 := by unfold Q; rw [pv_MX]
    have hQ3 : Q M x' y' = (bil (MX M x') y' y').re / (d : ℝ) ^ 2 := by unfold Q; rw [pv_MX]
    have hstep1 : Q M x y - η / 2 ≤ Q M x' y := by
      rw [hQ1, hQ2, div_sub' (by positivity), div_le_div_iff_of_pos_right hd2]
      linarith
    have hstep2 : Q M x' y - η / 2 ≤ Q M x' y' := by
      rw [hQ2', hQ3, div_sub' (by positivity), div_le_div_iff_of_pos_right hd2]
      linarith
    have hfin : Q M x' y' ≤ sSup {v | ∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧
        AmplitudeBound κ x ∧ AmplitudeBound κ y ∧ v = Q M x y} :=
      le_csSup hbdd ⟨x', y', hx'n, hy'n, hx'a, hy'a, rfl⟩
    linarith

end A8L41b

open QuantumSepPoly.Frobenius A8L41 A8L41b in
/-- Lemma 4.1, pp.15–16, with the source parameter formulas. -/
theorem solution : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
  ∀ γ η : ℝ, 0 ≤ γ → 0 < η → η < 1 →
    kappaParam γ η ≤ C*(1+γ+1/η)^k ∧ deltaParam γ η ≤ C*(1+γ+1/η)^k ∧
    ∀ (d : ℕ), 0 < d → deltaParam γ η ≤ d → ∀ (M : Bip d), FlatInput M γ →
      sphereValue M ≤ boundedSphereValue M (kappaParam γ η) + η := by
  refine ⟨96 * 625 * 14 ^ 12, 30, by positivity, ?_⟩
  intro γ η hγ hη hη1
  refine ⟨kappa_bound γ η hγ hη hη1, delta_bound γ η hγ hη hη1, ?_⟩
  intro d hd hΔd M hM
  exact main_ineq γ η hγ hη d hd (fun hγ0 => dim_conds γ η hγ hη hη1 hγ0 d hΔd) M hM
