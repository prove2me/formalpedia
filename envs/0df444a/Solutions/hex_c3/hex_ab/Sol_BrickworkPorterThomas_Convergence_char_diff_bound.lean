-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.char_diff_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:00.192727+00:00
-- url     : https://prove2.me/submissions/27b61c1d-40eb-43f4-b45b-a4f594cc61ed

import Mathlib
import Theorems.hex_4b.hex_55.Thm_OAI_SevenEighths_LogarithmicControl_three_circles
open MeasureTheory Complex Set
namespace BPT_F1
noncomputable def F (m : Measure ℝ) (L : ℝ) (s : ℂ) : ℂ := ∫ x in Iic L, cexp (-s * x) ∂m
section
variable {m : Measure ℝ} [IsFiniteMeasure m]
lemma integrable_of_supp {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (hm : ∀ᵐ x ∂m, x ∈ Icc (0:ℝ) 1) : Integrable f m := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc (0:ℝ) 1))
  exact Integrable.of_bound hf.aestronglyMeasurable C (by filter_upwards [hm] with x hx using hC x hx)
lemma F_diff (hm : ∀ᵐ x ∂m, x ∈ Icc (0:ℝ) 1) (L : ℝ) : Differentiable ℂ (F m L) := by
  have hset : ProbabilityTheory.integrableExpSet id (m.restrict (Iic L)) = univ := by
    ext t
    simp only [ProbabilityTheory.integrableExpSet, mem_setOf_eq, id, mem_univ, iff_true]
    exact (integrable_of_supp (f := fun x : ℝ => Real.exp (t * x)) (by fun_prop) hm).restrict
  have hd := ProbabilityTheory.differentiableOn_complexMGF (X := id) (μ := m.restrict (Iic L))
  rw [hset, interior_univ] at hd
  simp only [mem_univ, setOf_true] at hd
  have hd' := differentiableOn_univ.1 hd
  have : F m L = fun s => ProbabilityTheory.complexMGF id (m.restrict (Iic L)) (-s) := by
    funext s; rfl
  rw [this]
  exact hd'.comp differentiable_neg
lemma taylor_part (hm : ∀ᵐ x ∂m, x ∈ Icc (0:ℝ) 1) (k : ℕ) (L : ℝ) (hL : 0 < L) (s : ℂ)
    (hs : ‖s‖ * L ≤ k / 4) :
    ‖F m L s - ∑ r ∈ Finset.range k, (-s) ^ r / (r.factorial : ℂ) * ((∫ x, x ^ r ∂m : ℝ) : ℂ)‖ ≤
      (2 * ‖s‖ ^ k / k.factorial + Real.exp (‖s‖ * L) / L ^ k) * ∫ x, x ^ k ∂m := by
  set P : ℝ → ℂ := fun x => ∑ r ∈ Finset.range k, (-s * x) ^ r / (r.factorial : ℂ) with hPdef
  have hPc : Continuous P := by fun_prop
  have hPint : Integrable P m := integrable_of_supp hPc hm
  have heint : Integrable (fun x : ℝ => cexp (-s * x)) m := integrable_of_supp (by fun_prop) hm
  have hkint : Integrable (fun x : ℝ => x ^ k) m := integrable_of_supp (by fun_prop) hm
  have hIP : ∫ x, P x ∂m = ∑ r ∈ Finset.range k, (-s) ^ r / (r.factorial : ℂ) * ((∫ x, x ^ r ∂m : ℝ) : ℂ) := by
    rw [hPdef, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [show (fun a : ℝ => (-s * (a:ℂ)) ^ r / (r.factorial : ℂ)) =
          fun a => (-s) ^ r / (r.factorial : ℂ) * ((a ^ r : ℝ) : ℂ) by funext a; push_cast; ring]
      rw [integral_const_mul, integral_complex_ofReal]
    · intro r _; exact integrable_of_supp (by fun_prop) hm
  have hsplit := integral_add_compl (measurableSet_Iic (a := L)) hPint
  rw [compl_Iic] at hsplit
  have key : F m L s - ∫ x, P x ∂m =
      (∫ x in Iic L, (cexp (-s * x) - P x) ∂m) - ∫ x in Ioi L, P x ∂m := by
    rw [← hsplit, integral_sub heint.integrableOn hPint.integrableOn]; simp only [F]; ring
  rw [← hIP, key]
  have hk0 : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have b1 : ‖∫ x in Iic L, (cexp (-s * x) - P x) ∂m‖ ≤ 2 * ‖s‖ ^ k / k.factorial * ∫ x, x ^ k ∂m := by
    calc _ ≤ ∫ x in Iic L, 2 * ‖s‖ ^ k / k.factorial * x ^ k ∂m := by
          apply norm_integral_le_of_norm_le (hkint.const_mul _).integrableOn
          rw [ae_restrict_iff' measurableSet_Iic]
          filter_upwards [hm] with x hx hxL
          have hx0 : 0 ≤ x := hx.1
          have hxL' : x ≤ L := hxL
          have hn : ‖-s * (x:ℂ)‖ = ‖s‖ * x := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0]
          have hcond : ‖-s * (x:ℂ)‖ / (k.succ : ℝ) ≤ 1 / 2 := by
            rw [hn, div_le_iff₀ (by positivity)]
            have : ‖s‖ * x ≤ ‖s‖ * L := mul_le_mul_of_nonneg_left hxL' (norm_nonneg _)
            push_cast; linarith
          have := Complex.exp_bound' hcond
          rw [hn] at this
          calc ‖cexp (-s * x) - P x‖ ≤ (‖s‖ * x) ^ k / k.factorial * 2 := this
            _ = 2 * ‖s‖ ^ k / k.factorial * x ^ k := by rw [mul_pow]; ring
      _ ≤ ∫ x, 2 * ‖s‖ ^ k / k.factorial * x ^ k ∂m := by
          apply setIntegral_le_integral (hkint.const_mul _)
          filter_upwards [hm] with x hx
          have := hx.1; positivity
      _ = _ := integral_const_mul _ _
  have b2 : ‖∫ x in Ioi L, P x ∂m‖ ≤ Real.exp (‖s‖ * L) / L ^ k * ∫ x, x ^ k ∂m := by
    calc _ ≤ ∫ x in Ioi L, Real.exp (‖s‖ * L) / L ^ k * x ^ k ∂m := by
          apply norm_integral_le_of_norm_le (hkint.const_mul _).integrableOn
          rw [ae_restrict_iff' measurableSet_Ioi]
          filter_upwards [hm] with x hx hxL
          have hx0 : 0 ≤ x := hx.1
          have hxL' : L < x := hxL
          have h1 : 1 ≤ x / L := by rw [le_div_iff₀ hL]; linarith
          calc ‖P x‖ ≤ ∑ r ∈ Finset.range k, ‖(-s * x) ^ r / (r.factorial : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ r ∈ Finset.range k, (x / L) ^ k * ((‖s‖ * L) ^ r / r.factorial) := by
                refine Finset.sum_le_sum (fun r hr => ?_)
                have hr' : r ≤ k := (Finset.mem_range.1 hr).le
                rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real,
                  Real.norm_of_nonneg hx0, Complex.norm_natCast]
                have hrf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
                rw [mul_div_assoc']
                apply div_le_div_of_nonneg_right _ hrf.le
                have : (‖s‖ * x) ^ r = (‖s‖ * L) ^ r * (x / L) ^ r := by
                  rw [← mul_pow]; congr 1; field_simp
                rw [this]
                have h2 : (x / L) ^ r ≤ (x / L) ^ k := pow_le_pow_right₀ h1 hr'
                have h3 : 0 ≤ (‖s‖ * L) ^ r := by positivity
                nlinarith
            _ = (x / L) ^ k * ∑ r ∈ Finset.range k, (‖s‖ * L) ^ r / r.factorial := by
                rw [Finset.mul_sum]
            _ ≤ (x / L) ^ k * Real.exp (‖s‖ * L) := by
                apply mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) k)
                positivity
            _ = Real.exp (‖s‖ * L) / L ^ k * x ^ k := by rw [div_pow]; ring
      _ ≤ ∫ x, Real.exp (‖s‖ * L) / L ^ k * x ^ k ∂m := by
          apply setIntegral_le_integral (hkint.const_mul _)
          filter_upwards [hm] with x hx
          have := hx.1; positivity
      _ = _ := integral_const_mul _ _
  calc _ ≤ ‖∫ x in Iic L, (cexp (-s * x) - P x) ∂m‖ + ‖∫ x in Ioi L, P x ∂m‖ := norm_sub_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add b1 b2
lemma half_plane (hm : ∀ᵐ x ∂m, x ∈ Icc (0:ℝ) 1) (k : ℕ) (L b : ℝ) (hb : 0 ≤ b)
    (hbL : b * L ≤ k / 2) (s : ℂ) (hs : -b ≤ s.re) :
    ‖F m L s‖ ≤ ∑ j ∈ Finset.range k, b ^ j / j.factorial * ∫ x, x ^ j ∂m +
      2 * b ^ k / k.factorial * ∫ x, x ^ k ∂m := by
  set Q : ℝ → ℝ := fun x => ∑ j ∈ Finset.range k, b ^ j / j.factorial * x ^ j +
      2 * b ^ k / k.factorial * x ^ k with hQ
  have hQint : Integrable Q m := integrable_of_supp (by fun_prop) hm
  have hQi : ∫ x, Q x ∂m = ∑ j ∈ Finset.range k, b ^ j / j.factorial * ∫ x, x ^ j ∂m +
      2 * b ^ k / k.factorial * ∫ x, x ^ k ∂m := by
    rw [hQ, integral_add, integral_finsetSum, integral_const_mul]
    · congr 1; refine Finset.sum_congr rfl (fun j _ => integral_const_mul _ _)
    · intro j _; exact integrable_of_supp (by fun_prop) hm
    · exact integrable_of_supp (by fun_prop) hm
    · exact integrable_of_supp (by fun_prop) hm
  rw [← hQi]
  calc ‖F m L s‖ ≤ ∫ x in Iic L, Q x ∂m := by
        apply norm_integral_le_of_norm_le hQint.integrableOn
        rw [ae_restrict_iff' measurableSet_Iic]
        filter_upwards [hm] with x hx hxL
        have hx0 : 0 ≤ x := hx.1
        have hxL' : x ≤ L := hxL
        rw [Complex.norm_exp]
        have hre : (-s * (x:ℂ)).re = -s.re * x := by simp
        rw [hre]
        have e1 : Real.exp (-s.re * x) ≤ Real.exp (b * x) := by
          apply Real.exp_le_exp.2; nlinarith
        refine e1.trans ?_
        have hn : ‖((b * x : ℝ) : ℂ)‖ = b * x := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hcond : ‖((b * x : ℝ) : ℂ)‖ / (k.succ : ℝ) ≤ 1 / 2 := by
          rw [hn, div_le_iff₀ (by positivity)]
          have : b * x ≤ b * L := mul_le_mul_of_nonneg_left hxL' hb
          push_cast; linarith
        have h := Complex.exp_bound' hcond
        rw [hn] at h
        have h' : |Real.exp (b * x) - ∑ j ∈ Finset.range k, (b * x) ^ j / j.factorial| ≤
            (b * x) ^ k / k.factorial * 2 := by
          have : ((Real.exp (b * x) - ∑ j ∈ Finset.range k, (b * x) ^ j / j.factorial : ℝ) : ℂ) =
              cexp ((b * x : ℝ) : ℂ) - ∑ j ∈ Finset.range k, (((b * x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ) := by
            push_cast; rfl
          rw [← Real.norm_eq_abs, ← Complex.norm_real, this]; exact h
        have h'' := (abs_le.1 h').2
        simp only [hQ]
        have : ∑ j ∈ Finset.range k, (b * x) ^ j / j.factorial =
            ∑ j ∈ Finset.range k, b ^ j / j.factorial * x ^ j := by
          refine Finset.sum_congr rfl (fun j _ => ?_); rw [mul_pow]; ring
        rw [mul_pow, this] at h''
        have e2 : b ^ k * x ^ k / k.factorial * 2 = 2 * b ^ k / k.factorial * x ^ k := by ring
        rw [e2] at h''
        linarith
    _ ≤ ∫ x, Q x ∂m := by
        apply setIntegral_le_integral hQint
        filter_upwards [hm] with x hx
        have := hx.1
        simp only [hQ, Pi.zero_apply]
        positivity
lemma tail (hm : ∀ᵐ x ∂m, x ∈ Icc (0:ℝ) 1) (k : ℕ) (L : ℝ) (hL : 0 < L) (t : ℝ) :
    ‖charFun m t - F m L (-(t:ℂ) * I)‖ ≤ (∫ x, x ^ k ∂m) / L ^ k := by
  have hint : Integrable (fun x : ℝ => cexp (t * x * I)) m := integrable_of_supp (by fun_prop) hm
  have hkint : Integrable (fun x : ℝ => x ^ k) m := integrable_of_supp (by fun_prop) hm
  have hsplit := integral_add_compl (measurableSet_Iic (a := L)) hint
  rw [compl_Iic] at hsplit
  have hF : F m L (-(t:ℂ) * I) = ∫ x in Iic L, cexp (t * x * I) ∂m := by
    simp only [F]; congr 1; ext x; congr 1; ring
  rw [charFun_apply_real, ← hsplit, hF, add_sub_cancel_left]
  calc _ ≤ ∫ x in Ioi L, (L ^ k)⁻¹ * x ^ k ∂m := by
        apply norm_integral_le_of_norm_le (hkint.const_mul _).integrableOn
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards [hm] with x hx hxL
        have hxL' : L < x := hxL
        rw [Complex.norm_exp]
        have : (↑t * ↑x * I).re = 0 := by simp
        rw [this, Real.exp_zero]
        rw [← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hL.le hxL'.le k
    _ ≤ ∫ x, (L ^ k)⁻¹ * x ^ k ∂m := by
        apply setIntegral_le_integral (hkint.const_mul _)
        filter_upwards [hm] with x hx
        have := hx.1; positivity
    _ = _ := by rw [integral_const_mul, inv_mul_eq_div]
end
lemma exp_quarter_lt : Real.exp (1/4) < 4/3 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1/4) (by norm_num) (by norm_num)
  norm_num at this ⊢; linarith
lemma fact_div (k : ℕ) (hk : 1 ≤ k) (d : ℝ) (hd : 0 < d) :
    (k.factorial : ℝ) / d ^ k / (2 * k / d) ^ k ≤ (1/2) ^ k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have e : (k.factorial : ℝ) / d ^ k / (2 * k / d) ^ k = (k.factorial : ℝ) / ((2:ℝ) ^ k * (k:ℝ) ^ k) := by
    rw [div_pow, mul_pow]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have : (k.factorial : ℝ) ≤ (k:ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  calc (k.factorial : ℝ) ≤ (k:ℝ) ^ k := this
    _ = (1/2) ^ k * ((2:ℝ) ^ k * (k:ℝ) ^ k) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
lemma mom_mu_le {μ ν : Measure ℝ} {k : ℕ} {d : ℝ} (hd : 2 ≤ d)
    (hmom : ∀ j ≤ k, |∫ x, x ^ j ∂μ - ∫ x, x ^ j ∂ν| ≤ (d ^ k)⁻¹)
    (hν : ∀ j ≤ k, ∫ x, x ^ j ∂ν ≤ (j.factorial : ℝ) / d ^ j) :
    ∀ j ≤ k, ∫ x, x ^ j ∂μ ≤ 2 * ((j.factorial : ℝ) / d ^ j) := by
  intro j hj
  have h1 := (abs_le.1 (hmom j hj)).2
  have h2 := hν j hj
  have h3 : (d ^ k)⁻¹ ≤ (d ^ j)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hj)
  have h4 : (d ^ j)⁻¹ ≤ (j.factorial : ℝ) / d ^ j := by
    rw [inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
  linarith
lemma F_half_bound {m : Measure ℝ} [IsFiniteMeasure m] (hm : ∀ᵐ x ∂m, x ∈ Icc (0:ℝ) 1)
    (k : ℕ) (hk : 1 ≤ k) (d : ℝ) (hd : 2 ≤ d)
    (hmom : ∀ j ≤ k, ∫ x, x ^ j ∂m ≤ 2 * ((j.factorial : ℝ) / d ^ j)) (s : ℂ)
    (hs : -(d/4) ≤ s.re) : ‖F m (2 * k / d) s‖ ≤ 5 := by
  have hd0 : 0 < d := by linarith
  have hbL : d / 4 * (2 * k / d) ≤ k / 2 := by rw [le_iff_eq_or_lt]; left; field_simp; ring
  refine (half_plane hm k (2 * k / d) (d/4) (by positivity) hbL s hs).trans ?_
  have hterm : ∀ j ≤ k, (d/4) ^ j / j.factorial * ∫ x, x ^ j ∂m ≤ 2 * (1/4) ^ j := by
    intro j hj
    have hf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    calc (d/4) ^ j / j.factorial * ∫ x, x ^ j ∂m ≤ (d/4) ^ j / j.factorial * (2 * ((j.factorial : ℝ) / d ^ j)) :=
          mul_le_mul_of_nonneg_left (hmom j hj) (by positivity)
      _ = 2 * (1/4) ^ j := by rw [div_pow, div_pow]; field_simp; simp
  have hsum : ∑ j ∈ Finset.range k, (d/4) ^ j / j.factorial * ∫ x, x ^ j ∂m ≤ 4 := by
    calc _ ≤ ∑ j ∈ Finset.range k, 2 * (1/2:ℝ) ^ j := by
          refine Finset.sum_le_sum (fun j hj => (hterm j (Finset.mem_range.1 hj).le).trans ?_)
          gcongr; norm_num
      _ = 2 * ∑ j ∈ Finset.range k, (1/2:ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ 2 * 2 := by gcongr; exact sum_geometric_two_le k
      _ = 4 := by norm_num
  have hlast : 2 * (d/4) ^ k / k.factorial * ∫ x, x ^ k ∂m ≤ 1 := by
    have := hterm k le_rfl
    have h14 : (1/4:ℝ) ^ k ≤ 1/4 := by
      calc (1/4:ℝ) ^ k ≤ (1/4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1/4 := by norm_num
    have e : 2 * (d/4) ^ k / k.factorial * ∫ x, x ^ k ∂m = 2 * ((d/4) ^ k / k.factorial * ∫ x, x ^ k ∂m) := by ring
    rw [e]; linarith
  linarith
lemma disc_bound {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hmν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1)
    (k : ℕ) (hk : 2 ≤ k) (d : ℝ) (hd : 2 ≤ d)
    (hmom : ∀ j ≤ k, |∫ x, x ^ j ∂μ - ∫ x, x ^ j ∂ν| ≤ (d ^ k)⁻¹)
    (hν : ∀ j ≤ k, ∫ x, x ^ j ∂ν ≤ (j.factorial : ℝ) / d ^ j) (s : ℂ) (hs : ‖s‖ ≤ d / 8) :
    ‖F μ (2 * k / d) s - F ν (2 * k / d) s‖ ≤ 10 * (7/10) ^ k := by
  have hd0 : 0 < d := by linarith
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  set L := 2 * (k:ℝ) / d with hL
  have hL0 : 0 < L := by positivity
  have hsL : ‖s‖ * L ≤ k / 4 := by
    calc ‖s‖ * L ≤ d / 8 * L := mul_le_mul_of_nonneg_right hs hL0.le
      _ = k / 4 := by rw [hL]; field_simp; ring
  have tμ := taylor_part hmμ k L hL0 s hsL
  have tν := taylor_part hmν k L hL0 s hsL
  set T := 2 * ‖s‖ ^ k / k.factorial + Real.exp (‖s‖ * L) / L ^ k with hT
  have hT0 : 0 ≤ T := by positivity
  set Pμ := ∑ r ∈ Finset.range k, (-s) ^ r / (r.factorial : ℂ) * ((∫ x, x ^ r ∂μ : ℝ) : ℂ)
  set Pν := ∑ r ∈ Finset.range k, (-s) ^ r / (r.factorial : ℂ) * ((∫ x, x ^ r ∂ν : ℝ) : ℂ)
  have hmμk := mom_mu_le hd hmom hν k le_rfl
  have hmνk := hν k le_rfl
  have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hE : T * ∫ x, x ^ k ∂μ + T * ∫ x, x ^ k ∂ν ≤ 6 * (1/8) ^ k + 3 * (2/3) ^ k := by
    have h1 : T * ∫ x, x ^ k ∂μ + T * ∫ x, x ^ k ∂ν ≤ T * (3 * ((k.factorial : ℝ) / d ^ k)) := by
      rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hT0; linarith
    refine h1.trans ?_
    have hs8 : ‖s‖ ^ k ≤ (d/8) ^ k := pow_le_pow_left₀ (norm_nonneg _) hs k
    have hex : Real.exp (‖s‖ * L) ≤ (4/3) ^ k := by
      calc Real.exp (‖s‖ * L) ≤ Real.exp (k * (1/4)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1/4) ^ k := by rw [Real.exp_nat_mul]
        _ ≤ (4/3) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le exp_quarter_lt.le k
    have hfd := fact_div k hk1 d hd0
    have e1 : T * (3 * ((k.factorial : ℝ) / d ^ k)) =
        6 * (‖s‖ ^ k / d ^ k) + 3 * Real.exp (‖s‖ * L) * ((k.factorial : ℝ) / d ^ k / L ^ k) := by
      rw [hT]; field_simp; ring
    rw [e1]
    have e2 : ‖s‖ ^ k / d ^ k ≤ (1/8) ^ k := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖s‖ ^ k ≤ (d/8) ^ k := hs8
        _ = (1/8) ^ k * d ^ k := by rw [← mul_pow]; ring_nf
    have e3 : 3 * Real.exp (‖s‖ * L) * ((k.factorial : ℝ) / d ^ k / L ^ k) ≤ 3 * (4/3) ^ k * (1/2) ^ k := by
      have : 0 ≤ (k.factorial : ℝ) / d ^ k / L ^ k := by positivity
      gcongr
    have e4 : (3:ℝ) * (4/3) ^ k * (1/2) ^ k = 3 * (2/3) ^ k := by
      rw [mul_assoc, ← mul_pow]; norm_num
    linarith
  have hP : ‖Pμ - Pν‖ ≤ 2 * (1/2) ^ k := by
    have e : Pμ - Pν = ∑ r ∈ Finset.range k, (-s) ^ r / (r.factorial : ℂ) *
        (((∫ x, x ^ r ∂μ - ∫ x, x ^ r ∂ν : ℝ)) : ℂ) := by
      simp only [Pμ, Pν, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_); push_cast; ring
    rw [e]
    calc _ ≤ ∑ r ∈ Finset.range k, ‖(-s) ^ r / (r.factorial : ℂ) *
            (((∫ x, x ^ r ∂μ - ∫ x, x ^ r ∂ν : ℝ)) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range k, (1/2) ^ k * (1/2:ℝ) ^ r := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hrk : r < k := Finset.mem_range.1 hr
          rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
            Real.norm_eq_abs]
          have hrf : (1:ℝ) ≤ r.factorial := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
          have hΔ := hmom r hrk.le
          have a1 : ‖s‖ ^ r / r.factorial ≤ (d/8) ^ r :=
            (div_le_self (by positivity) hrf).trans (pow_le_pow_left₀ (norm_nonneg _) hs r)
          obtain ⟨j, hj⟩ : ∃ j, k = r + j := ⟨k - r, by omega⟩
          have a2 : (d/8) ^ r * (d ^ k)⁻¹ ≤ (1/2) ^ k * (1/2:ℝ) ^ r := by
            have q1 : (d/8) ^ r * (d ^ k)⁻¹ = (1/8) ^ r * (d ^ j)⁻¹ := by
              rw [hj, pow_add, div_pow, one_div_pow]; field_simp
            have q2 : (d ^ j)⁻¹ ≤ (1/2:ℝ) ^ j := by
              rw [one_div_pow, ← inv_eq_one_div]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hd j)
            have q3 : (1/8:ℝ) ^ r ≤ (1/4) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
            have q4 : (1/2:ℝ) ^ k * (1/2) ^ r = (1/4) ^ r * (1/2) ^ j := by
              rw [hj, pow_add]
              have : (1/4:ℝ) ^ r = (1/2) ^ r * (1/2) ^ r := by rw [← mul_pow]; norm_num
              rw [this]; ring
            rw [q1, q4]
            exact mul_le_mul q3 q2 (by positivity) (by positivity)
          calc ‖s‖ ^ r / r.factorial * |∫ x, x ^ r ∂μ - ∫ x, x ^ r ∂ν|
              ≤ (d/8) ^ r * (d ^ k)⁻¹ := mul_le_mul a1 hΔ (abs_nonneg _) (by positivity)
            _ ≤ _ := a2
      _ = (1/2) ^ k * ∑ r ∈ Finset.range k, (1/2:ℝ) ^ r := by rw [Finset.mul_sum]
      _ ≤ (1/2) ^ k * 2 := by gcongr; exact sum_geometric_two_le k
      _ = 2 * (1/2) ^ k := by ring
  have hsplit : F μ L s - F ν L s = (F μ L s - Pμ) - (F ν L s - Pν) + (Pμ - Pν) := by ring
  have hfin : ‖F μ L s - F ν L s‖ ≤ 2 * (1/2) ^ k + 6 * (1/8) ^ k + 3 * (2/3) ^ k := by
    rw [hsplit]
    calc _ ≤ ‖(F μ L s - Pμ) - (F ν L s - Pν)‖ + ‖Pμ - Pν‖ := norm_add_le _ _
      _ ≤ (‖F μ L s - Pμ‖ + ‖F ν L s - Pν‖) + ‖Pμ - Pν‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  refine hfin.trans ?_
  have n1 : (1/8:ℝ) ^ k ≤ (1/2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have n2 : (2/3:ℝ) ^ k ≤ (7/10) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have n3 : (1/2:ℝ) ^ k = (7/10) ^ k * (5/7) ^ k := by rw [← mul_pow]; norm_num
  have n4 : (5/7:ℝ) ^ k ≤ (5/7) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have n5 : 0 ≤ (7/10:ℝ) ^ k := by positivity
  have n6 : (7/10:ℝ) ^ k * (5/7) ^ k ≤ (7/10) ^ k * (5/7) ^ 2 := mul_le_mul_of_nonneg_left n4 n5
  nlinarith
lemma mob_re (D : ℝ) (hD : 0 < D) (w : ℂ) (hw : ‖w‖ < 1) : -(D/2) ≤ ((D:ℂ) * w / (1 - w)).re := by
  have hxy : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have hx1 : w.re < 1 := by nlinarith [mul_self_nonneg w.im]
  have hN : 0 < (1 - w.re) * (1 - w.re) + -w.im * -w.im := by nlinarith [mul_self_nonneg w.im]
  rw [Complex.div_re, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero, zero_sub]
  rw [← add_div, le_div_iff₀ hN]
  nlinarith
lemma mob_small (D : ℝ) (hD : 0 < D) (w : ℂ) (hw : ‖w‖ ≤ 1/5) : ‖(D:ℂ) * w / (1 - w)‖ ≤ D / 4 := by
  have h1 : 4/5 ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at this; linarith
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg w]
lemma w0_normsq (t D : ℝ) (hD : 0 < D) :
    ‖(-(t:ℂ) * I) / (-(t:ℂ) * I + D)‖ ^ 2 = t ^ 2 / (t ^ 2 + D ^ 2) := by
  rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring_nf
lemma mob_inv (s D : ℂ) (hD : D ≠ 0) (hsD : s + D ≠ 0) : D * (s / (s + D)) / (1 - s / (s + D)) = s := by
  have h1 : 1 - s / (s + D) = D / (s + D) := by field_simp; ring
  rw [h1]; field_simp
lemma rpow_combine (a θ : ℝ) (ha : 0 ≤ a) :
    (10 * a) ^ (1 - θ) * (10:ℝ) ^ θ = 10 * a ^ (1 - θ) := by
  rw [Real.mul_rpow (by norm_num) ha]
  have : (10:ℝ) ^ (1 - θ) * 10 ^ θ = 10 := by
    rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
  calc (10:ℝ) ^ (1 - θ) * a ^ (1 - θ) * 10 ^ θ = ((10:ℝ) ^ (1 - θ) * 10 ^ θ) * a ^ (1 - θ) := by ring
    _ = 10 * a ^ (1 - θ) := by rw [this]
lemma h74 (k : ℕ) : (7/10:ℝ) ^ k ≤ Real.exp (-(k / 4)) := by
  have : (7/10:ℝ) ≤ Real.exp (-(1/4)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have := exp_quarter_lt; linarith
  calc (7/10:ℝ) ^ k ≤ Real.exp (-(1/4)) ^ k := pow_le_pow_left₀ (by norm_num) this k
    _ = Real.exp (-(k/4)) := by rw [← Real.exp_nat_mul]; ring_nf
lemma log5_le : Real.log 5 ≤ 2.08 := by
  have h8 : Real.log 5 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  have : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith
lemma three_circle_step (g : ℂ → ℂ) (w0 : ℂ) (k : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hdiff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsmall : ∀ w ∈ Metric.closedBall (0:ℂ) (1/5), ‖g w‖ ≤ 10 * (7/10) ^ k)
    (hbig : ∀ w ∈ Metric.ball (0:ℂ) 1, ‖g w‖ ≤ 10) (hsm : 1/5 < ‖w0‖) (hw1 : ‖w0‖ < 1)
    (hwq : q / 4 ≤ 1 - ‖w0‖ ^ 2) :
    ‖g w0‖ ≤ 10 * Real.exp (-(k / 136 * q)) := by
  set ρ := ‖w0‖ with hρ
  have hρ0 : 0 < ρ := by linarith
  set R := Real.sqrt ρ with hR
  have hρR : ρ < R := by rw [hR, Real.lt_sqrt hρ0.le]; nlinarith
  have hR1 : R < 1 := by rw [hR, Real.sqrt_lt' (by norm_num)]; linarith
  have tc := OAI.SevenEighths.LogarithmicControl.three_circles (g := g) (c := 0) (z := w0)
    (r := 1/5) (R := R) (S := 1) (A := 10 * (7/10) ^ k) (B := 10) (by norm_num)
    (by linarith) hR1 hdiff hsmall
    (fun w hw => hbig w (by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]; linarith))
    (by rw [sub_zero]; exact hsm.le) (by rw [sub_zero]; exact hρR.le)
  rw [sub_zero] at tc
  set θ := (Real.log ρ - Real.log (1/5)) / (Real.log R - Real.log (1/5)) with hθ
  have hlR : Real.log R = Real.log ρ / 2 := Real.log_sqrt hρ0.le
  have hl5 : Real.log (1/5) = -Real.log 5 := by rw [one_div, Real.log_inv]
  have hlog5 := log5_le
  have hlog5pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  set u := -Real.log ρ with hu
  have hu0 : 0 ≤ u := by
    have := Real.log_nonpos hρ0.le hw1.le; linarith
  have hρ5 : -Real.log 5 ≤ Real.log ρ := by
    rw [← hl5]; exact Real.log_le_log (by norm_num) hsm.le
  have huq : q / 8 ≤ u := by
    have h1 : Real.log (ρ ^ 2) ≤ ρ ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hb : Real.log R - Real.log (1/5) = Real.log 5 - u / 2 := by rw [hlR, hl5, hu]; ring
  have ha : Real.log ρ - Real.log (1/5) = Real.log 5 - u := by rw [hl5, hu]; ring
  have hb0 : 0 < Real.log 5 - u / 2 := by linarith
  have h1θ : 1 - θ = (u / 2) / (Real.log 5 - u / 2) := by
    rw [hθ, ha, hb, one_sub_div hb0.ne']; congr 1; ring
  have hX : q / 34 ≤ 1 - θ := by
    rw [h1θ, le_div_iff₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_left hlog5 hq0, mul_nonneg hq0 hu0]
  have hθ1 : 0 ≤ 1 - θ := le_trans (by positivity) hX
  refine tc.trans ?_
  have ha0 : (0:ℝ) ≤ (7/10) ^ k := by positivity
  rw [rpow_combine _ _ ha0]
  have e2 : ((7/10:ℝ) ^ k) ^ (1 - θ) ≤ Real.exp (-(k/4)) ^ (1 - θ) :=
    Real.rpow_le_rpow ha0 (h74 k) hθ1
  have e3 : Real.exp (-(k/4)) ^ (1 - θ) = Real.exp (-(k/4) * (1 - θ)) := by
    rw [← Real.exp_mul]
  have hk0 : (0:ℝ) ≤ k := by positivity
  have e4 : Real.exp (-(k/4) * (1 - θ)) ≤ Real.exp (-(k / 136 * q)) := by
    apply Real.exp_le_exp.2
    nlinarith
  nlinarith
end BPT_F1
open BPT_F1 in
theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ (μ ν : Measure ℝ) (k : ℕ) (d : ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 → ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 → 2 ≤ k → 2 ≤ d →
      (∀ j ≤ k, |∫ x, x ^ j ∂μ - ∫ x, x ^ j ∂ν| ≤ (d ^ k)⁻¹) →
      (∀ j ≤ k, ∫ x, x ^ j ∂ν ≤ (j.factorial : ℝ) / d ^ j) →
      ∀ t : ℝ, ‖charFun μ t - charFun ν t‖ ≤
        10 * Real.exp (-(c * k * d ^ 2 / (d ^ 2 + t ^ 2))) + 4 * (2 : ℝ) ^ (-(k : ℝ)) := by
  refine ⟨1/136, by norm_num, ?_⟩
  intro μ ν k d hμ hν hμs hνs hk hd hmom hνm t
  have hmμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.2 hμs
  have hmν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.2 hνs
  have hd0 : 0 < d := by linarith
  have hk1 : 1 ≤ k := by omega
  have hmμk := mom_mu_le hd hmom hνm
  have hmνk : ∀ j ≤ k, ∫ x, x ^ j ∂ν ≤ 2 * ((j.factorial : ℝ) / d ^ j) := by
    intro j hj
    have := hνm j hj
    have : 0 ≤ (j.factorial : ℝ) / d ^ j := by positivity
    linarith
  have hL0 : 0 < 2 * (k:ℝ) / d := by positivity
  have hD0 : 0 < d / 2 := by positivity
  have hs0D : -(t:ℂ) * I + ((d/2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hDne : (((d/2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hgw0 : (fun w : ℂ => F μ (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w)) -
      F ν (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w)))
      ((-(t:ℂ) * I) / (-(t:ℂ) * I + ((d/2 : ℝ) : ℂ))) =
      F μ (2 * k / d) (-(t:ℂ) * I) - F ν (2 * k / d) (-(t:ℂ) * I) := by
    simp only [mob_inv _ _ hDne hs0D]
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => F μ (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w)) -
      F ν (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w))) (Metric.ball 0 1) := by
    have hHd : Differentiable ℂ (fun s => F μ (2 * k / d) s - F ν (2 * k / d) s) :=
      (F_diff hmμ _).sub (F_diff hmν _)
    have hmob : DifferentiableOn ℂ (fun w : ℂ => ((d/2 : ℝ) : ℂ) * w / (1 - w)) (Metric.ball 0 1) := by
      apply DifferentiableOn.div (by fun_prop) (by fun_prop)
      intro w hw h
      rw [Metric.mem_ball, dist_zero_right] at hw
      have : w = 1 := by linear_combination -h
      rw [this, norm_one] at hw; linarith
    exact hHd.comp_differentiableOn hmob
  have hsmall : ∀ w ∈ Metric.closedBall (0:ℂ) (1/5),
      ‖F μ (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w)) -
        F ν (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w))‖ ≤ 10 * (7/10) ^ k := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have := mob_small (d/2) hD0 w hw
    exact disc_bound hmμ hmν k hk d hd hmom hνm _ (by linarith)
  have hbig : ∀ w ∈ Metric.ball (0:ℂ) 1,
      ‖F μ (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w)) -
        F ν (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w))‖ ≤ 10 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hre := mob_re (d/2) hD0 w hw
    have hre' : -(d/4) ≤ ((((d/2 : ℝ)) : ℂ) * w / (1 - w)).re := by linarith
    have a := F_half_bound hmμ k hk1 d hd hmμk _ hre'
    have b := F_half_bound hmν k hk1 d hd hmνk _ hre'
    exact (norm_sub_le _ _).trans (by linarith)
  have htail : ‖charFun μ t - charFun ν t -
      (F μ (2 * k / d) (-(t:ℂ) * I) - F ν (2 * k / d) (-(t:ℂ) * I))‖ ≤ 3 * (1/2) ^ k := by
    have a := tail hmμ k (2 * k / d) hL0 t
    have b := tail hmν k (2 * k / d) hL0 t
    have hfd := fact_div k hk1 d hd0
    have a' : (∫ x, x ^ k ∂μ) / (2 * k / d) ^ k ≤ 2 * (1/2) ^ k := by
      calc (∫ x, x ^ k ∂μ) / (2 * k / d) ^ k ≤ (2 * ((k.factorial : ℝ) / d ^ k)) / (2 * k / d) ^ k :=
            div_le_div_of_nonneg_right (hmμk k le_rfl) (by positivity)
        _ = 2 * ((k.factorial : ℝ) / d ^ k / (2 * k / d) ^ k) := by ring
        _ ≤ 2 * (1/2) ^ k := by gcongr
    have b' : (∫ x, x ^ k ∂ν) / (2 * k / d) ^ k ≤ (1/2) ^ k :=
      (div_le_div_of_nonneg_right (hνm k le_rfl) (by positivity)).trans hfd
    have e : charFun μ t - charFun ν t - (F μ (2 * k / d) (-(t:ℂ) * I) - F ν (2 * k / d) (-(t:ℂ) * I)) =
        (charFun μ t - F μ (2 * k / d) (-(t:ℂ) * I)) - (charFun ν t - F ν (2 * k / d) (-(t:ℂ) * I)) := by
      ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  set q : ℝ := d ^ 2 / (d ^ 2 + t ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; nlinarith [sq_nonneg t]
  have hnsq := w0_normsq t (d/2) hD0
  have hwq : q / 4 ≤ 1 - ‖(-(t:ℂ) * I) / (-(t:ℂ) * I + ((d/2 : ℝ) : ℂ))‖ ^ 2 := by
    rw [hnsq]
    have e1 : q / 4 = d ^ 2 / ((d ^ 2 + t ^ 2) * 4) := by rw [hq, div_div]
    have e2 : 1 - t ^ 2 / (t ^ 2 + (d/2) ^ 2) = d ^ 2 / (4 * t ^ 2 + d ^ 2) := by
      rw [one_sub_div (by positivity), div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [sq_nonneg d]
  have hw1 : ‖(-(t:ℂ) * I) / (-(t:ℂ) * I + ((d/2 : ℝ) : ℂ))‖ < 1 := by
    have : ‖(-(t:ℂ) * I) / (-(t:ℂ) * I + ((d/2 : ℝ) : ℂ))‖ ^ 2 < 1 := by
      rw [hnsq, div_lt_one (by positivity)]; nlinarith
    nlinarith [norm_nonneg ((-(t:ℂ) * I) / (-(t:ℂ) * I + ((d/2 : ℝ) : ℂ)))]
  have hHs0 : ‖F μ (2 * k / d) (-(t:ℂ) * I) - F ν (2 * k / d) (-(t:ℂ) * I)‖ ≤
      10 * Real.exp (-(1/136 * k * d ^ 2 / (d ^ 2 + t ^ 2))) := by
    have hcq : 1/136 * k * d ^ 2 / (d ^ 2 + t ^ 2) = k / 136 * q := by rw [hq]; ring
    rw [hcq, ← hgw0]
    by_cases hsm : ‖(-(t:ℂ) * I) / (-(t:ℂ) * I + ((d/2 : ℝ) : ℂ))‖ ≤ 1/5
    · refine (hsmall _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hsm)).trans ?_
      have hk0 : (0:ℝ) ≤ k := by positivity
      have : Real.exp (-(k / 4)) ≤ Real.exp (-(k / 136 * q)) := by
        apply Real.exp_le_exp.2; nlinarith
      have := h74 k
      linarith
    · exact three_circle_step (fun w : ℂ => F μ (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w)) -
        F ν (2 * k / d) (((d/2 : ℝ) : ℂ) * w / (1 - w)))
        ((-(t:ℂ) * I) / (-(t:ℂ) * I + ((d/2 : ℝ) : ℂ))) k q hq0 hdiff hsmall hbig
        (lt_of_not_ge hsm) hw1 hwq
  have h2k : (2:ℝ) ^ (-(k:ℝ)) = (1/2) ^ k := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [h2k]
  have hsum := norm_add_le (F μ (2 * k / d) (-(t:ℂ) * I) - F ν (2 * k / d) (-(t:ℂ) * I))
    (charFun μ t - charFun ν t - (F μ (2 * k / d) (-(t:ℂ) * I) - F ν (2 * k / d) (-(t:ℂ) * I)))
  rw [add_sub_cancel] at hsum
  have : (0:ℝ) ≤ (1/2) ^ k := by positivity
  linarith
