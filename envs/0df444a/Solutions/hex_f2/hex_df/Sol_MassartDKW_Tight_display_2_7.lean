-- Prove2me | solution 1 for MassartDKW.Tight.display_2_7
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T04:09:06.728598+00:00
-- url     : https://prove2.me/submissions/070d1b97-57b8-48cb-93a9-7ac07daff386

import Mathlib
import Definitions.hex_78.hex_ee.Def_MassartDKW_Tight_Analytic
set_option autoImplicit false
namespace MassartDKW.Tight.M27
open Filter Topology Real

lemma tend_log : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1)))
    atTop (𝓝 (Real.log (√π))) := by
  have h1 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1))) atTop (𝓝 (Real.log (√π))) :=
    ((Real.continuousAt_log (by positivity)).tendsto).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun k : ℕ => 1 / (12 * ((k:ℝ)+1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/12)
    simp only [mul_zero] at this
    refine this.congr (fun k => ?_)
    field_simp
  simpa using h1.sub h2

lemma tend_log2 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1) + 1))
    atTop (𝓝 (Real.log (√π))) := by
  have h1 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1))) atTop (𝓝 (Real.log (√π))) :=
    ((Real.continuousAt_log (by positivity)).tendsto).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun k : ℕ => 1 / (12 * ((k:ℝ)+1) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/12)
    have h3 : Tendsto (fun k : ℕ => 1 / (12 * ((k:ℝ)+1) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) (by simpa using this)
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact h3
  simpa using h1.sub h2

lemma log_upper (k : ℕ) :
    Real.log (Stirling.stirlingSeq (k+1)) ≤ Real.log (√π) + 1 / (12 * ((k:ℝ)+1)) := by
  have hm : Monotone (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1))) := by
    apply monotone_nat_of_le_succ
    intro k
    have := Stirling.log_stirlingSeq_sdiff_le (k+1)
    push_cast at this ⊢
    have e : 1 / (12 * ((k:ℝ)+1) * ((k:ℝ)+1+1)) = 1 / (12 * ((k:ℝ)+1)) - 1 / (12 * ((k:ℝ)+1+1)) := by
      field_simp; ring
    rw [e] at this
    linarith
  have := hm.ge_of_tendsto tend_log k
  linarith

lemma log_lower (k : ℕ) :
    Real.log (√π) + 1 / (12 * ((k:ℝ)+1) + 1) ≤ Real.log (Stirling.stirlingSeq (k+1)) := by
  have hm : Antitone (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1) + 1)) := by
    apply antitone_nat_of_succ_le
    intro k
    have hs := Stirling.log_stirlingSeq_sdiff_hasSum k
    have h0 := le_hasSum hs 0 (fun i _ => by positivity)
    simp only [Nat.cast_add, Nat.cast_one, zero_add, pow_one, Nat.cast_zero] at h0
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have e : 1 / (12 * ((k:ℝ)+1) + 1) - 1 / (12 * ((k:ℝ)+1+1) + 1) ≤
        1 / (2 * ((k:ℝ) + 1) + 1) * (1 / (2 * ((k:ℝ) + 1) + 1)) ^ 2 * 0 + 1 / (2 * (1:ℝ) + 1) * (1 / (2 * ((k:ℝ) + 1) + 1)) ^ 2 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    have : Real.log (Stirling.stirlingSeq (k+2)) = Real.log (Stirling.stirlingSeq (k+1+1)) := rfl
    simp only [Nat.cast_add, Nat.cast_one] at *
    linarith
  have := hm.le_of_tendsto tend_log2 k
  linarith


lemma fact_eq (k : ℕ) : (((k+1).factorial : ℕ) : ℝ) =
    Stirling.stirlingSeq (k+1) * (√(2 * π * ((k:ℝ)+1)) / √π * ((((k:ℝ)+1) / exp 1)^(k+1))) := by
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : √(2 * π * ((k:ℝ)+1)) = √π * √(2 * ((k:ℝ)+1)) := by
    rw [show 2 * π * ((k:ℝ)+1) = π * (2 * ((k:ℝ)+1)) by ring, Real.sqrt_mul Real.pi_pos.le]
  rw [h2]
  unfold Stirling.stirlingSeq
  have : 0 < √(2 * (((k+1:ℕ):ℝ))) := Real.sqrt_pos.2 (by positivity)
  push_cast at *
  field_simp

lemma fact_up (n : ℕ) (hn : 1 ≤ n) :
    ((n.factorial : ℕ) : ℝ) ≤ √(2 * π * n) * (n / exp 1)^n * exp (1 / (12 * (n:ℝ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h := Real.exp_le_exp.2 (log_upper k)
  rw [Real.exp_log (Stirling.stirlingSeq'_pos k), Real.exp_add, Real.exp_log hp] at h
  rw [fact_eq]
  push_cast
  have hq : 0 ≤ √(2 * π * ((k:ℝ)+1)) / √π * ((((k:ℝ)+1) / exp 1)^(k+1)) := by positivity
  calc _ ≤ (√π * exp (1 / (12 * ((k:ℝ)+1)))) * (√(2 * π * ((k:ℝ)+1)) / √π * ((((k:ℝ)+1) / exp 1)^(k+1))) :=
        mul_le_mul_of_nonneg_right h hq
    _ = _ := by field_simp

lemma fact_lo (n : ℕ) (hn : 1 ≤ n) :
    √(2 * π * n) * (n / exp 1)^n * exp (1 / (12 * (n:ℝ) + 1)) ≤ ((n.factorial : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h := Real.exp_le_exp.2 (log_lower k)
  rw [Real.exp_log (Stirling.stirlingSeq'_pos k), Real.exp_add, Real.exp_log hp] at h
  rw [fact_eq]
  push_cast
  have hq : 0 ≤ √(2 * π * ((k:ℝ)+1)) / √π * ((((k:ℝ)+1) / exp 1)^(k+1)) := by positivity
  calc _ = (√π * exp (1 / (12 * ((k:ℝ)+1) + 1))) * (√(2 * π * ((k:ℝ)+1)) / √π * ((((k:ℝ)+1) / exp 1)^(k+1))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h hq

lemma choose_bd (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    (((j+m).choose j : ℕ) : ℝ) ≤ √(((j:ℝ)+m) / (2 * π * j * m)) * (((j:ℝ)+m)^(j+m) / ((j:ℝ)^j * (m:ℝ)^m))
      * exp (-(1 / (12 * (j:ℝ) + 1))) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hN : (1:ℕ) ≤ j + m := by omega
  have hc : (((j+m).choose j : ℕ) : ℝ) * ((j.factorial : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ)
      = (((j+m).factorial : ℕ) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + m by omega)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hjf : 0 < ((j.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hmf : 0 < ((m.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hch : (((j+m).choose j : ℕ) : ℝ) = (((j+m).factorial : ℕ) : ℝ) / (((j.factorial : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), ← hc]; ring
  have U := fact_up (j+m) hN
  have Lj := fact_lo j hj
  have Lm := fact_lo m hm
  push_cast at U
  set Nn : ℝ := (j:ℝ) + m with hNn
  have hNp : 0 < Nn := by positivity
  have hJ : 0 < √(2 * π * j) * (j / exp 1)^j * exp (1 / (12 * (j:ℝ) + 1)) := by positivity
  have hM : 0 < √(2 * π * m) * (m / exp 1)^m * exp (1 / (12 * (m:ℝ) + 1)) := by positivity
  have step : (((j+m).choose j : ℕ) : ℝ) ≤ (√(2 * π * Nn) * (Nn / exp 1)^(j+m) * exp (1 / (12 * Nn))) /
      ((√(2 * π * j) * (j / exp 1)^j * exp (1 / (12 * (j:ℝ) + 1))) *
        (√(2 * π * m) * (m / exp 1)^m * exp (1 / (12 * (m:ℝ) + 1)))) := by
    rw [hch]
    exact div_le_div₀ (by positivity) U (by positivity) (mul_le_mul Lj Lm hM.le (by positivity))
  refine step.trans ?_
  have hs : √(2 * π * Nn) / (√(2 * π * j) * √(2 * π * m)) = √(Nn / (2 * π * j * m)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have hpow : (Nn / exp 1)^(j+m) / ((j / exp 1)^j * (m / exp 1)^m) = Nn^(j+m) / ((j:ℝ)^j * (m:ℝ)^m) := by
    rw [div_pow, div_pow, div_pow, pow_add (exp 1) j m]
    have : exp 1 ^ j ≠ 0 := by positivity
    have : exp 1 ^ m ≠ 0 := by positivity
    field_simp
  have hexp : exp (1 / (12 * Nn)) / (exp (1 / (12 * (j:ℝ) + 1)) * exp (1 / (12 * (m:ℝ) + 1))) ≤
      exp (-(1 / (12 * (j:ℝ) + 1))) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    apply Real.exp_le_exp.2
    have : 1 / (12 * Nn) ≤ 1 / (12 * (m:ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (1:ℝ) ≤ j := by exact_mod_cast hj
      rw [hNn]; nlinarith
    linarith
  calc _ = (√(2 * π * Nn) / (√(2 * π * j) * √(2 * π * m))) *
        ((Nn / exp 1)^(j+m) / ((j / exp 1)^j * (m / exp 1)^m)) *
        (exp (1 / (12 * Nn)) / (exp (1 / (12 * (j:ℝ) + 1)) * exp (1 / (12 * (m:ℝ) + 1)))) := by
        field_simp
    _ ≤ √(Nn / (2 * π * j * m)) * (Nn^(j+m) / ((j:ℝ)^j * (m:ℝ)^m)) * exp (-(1 / (12 * (j:ℝ) + 1))) := by
        rw [hs, hpow]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)


noncomputable def gg (u : ℝ) : ℝ := -Real.log (1 - u) - u - 3 * u ^ 2 / (6 - 4 * u)

lemma gg_deriv (u : ℝ) (h : u < 1) :
    HasDerivAt gg (u ^ 3 / ((1 - u) * (3 - 2 * u) ^ 2)) u := by
  have h1 : (1 - u) ≠ 0 := by linarith
  have h2 : (6 - 4 * u) ≠ 0 := by linarith
  have d1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
  have d2 := d1.log h1
  have d3 : HasDerivAt (fun u : ℝ => 3 * u ^ 2) (3 * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul 3
  have d4 : HasDerivAt (fun u : ℝ => 6 - 4 * u) (-4) u := by
    simpa using ((hasDerivAt_id u).const_mul 4).const_sub 6
  have d5 := d3.div d4 h2
  have d6 := ((d2.neg.sub (hasDerivAt_id u)).sub d5)
  have d7 : HasDerivAt gg (-(-1 / (1 - u)) - 1 - (3 * (2 * u) * (6 - 4 * u) - 3 * u ^ 2 * -4) / (6 - 4 * u) ^ 2) u := d6
  refine d7.congr_deriv ?_
  have : (3 - 2 * u) ≠ 0 := by linarith
  rw [show (6 - 4 * u) = 2 * (3 - 2 * u) by ring]
  obtain ⟨v, hv⟩ : ∃ v, v = 3 - 2 * u := ⟨_, rfl⟩
  have hu : u = (3 - v) / 2 := by linarith
  rw [← hv] at this ⊢
  rw [hu] at h1 ⊢
  have hv1 : v - 1 ≠ 0 := by intro h0; apply h1; linarith
  have h1' : 1 - (3 - v) / 2 = (v - 1) / 2 := by ring
  rw [h1']
  field_simp
  ring

lemma gg_nonneg (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) : 0 ≤ gg u := by
  have hmono : MonotoneOn gg (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · intro v hv
      exact (gg_deriv v (by linarith [hv.2])).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact (gg_deriv v (by linarith [hv.2])).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(gg_deriv v (by linarith [hv.2])).deriv]
      have : 0 < 1 - v := by linarith [hv.2]
      have h3 : 0 < v := hv.1
      positivity
  have := hmono ⟨le_refl _, h0⟩ ⟨h0, le_refl _⟩ h0
  have g0 : gg 0 = 0 := by simp [gg]
  linarith

lemma key_log (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    u + u ^ 2 / (2 * (1 - 2 * u / 3)) ≤ -Real.log (1 - u) := by
  have := gg_nonneg u h0 h1
  unfold gg at this
  have e : 3 * u ^ 2 / (6 - 4 * u) = u ^ 2 / (2 * (1 - 2 * u / 3)) := by
    have : (6 - 4 * u) ≠ 0 := by linarith
    rw [show 2 * (1 - 2 * u / 3) = (6 - 4 * u) / 3 by ring]
    field_simp
  linarith


lemma core (x : ℝ) (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) (hx : 0 < x) (hb : x < m) :
    x * (((j:ℝ)+x)^j * ((j:ℝ)+x)⁻¹) * ((m:ℝ) - x)^m / ((j:ℝ)^j * (m:ℝ)^m) ≤
      x / j * (1 + x / j)⁻¹ *
        exp (-((j:ℝ) * phi (x / j)) - x^2 / 2 * (1 / ((j:ℝ) + 2 * x / 3) + 1 / ((m:ℝ) - 2 * x / 3))) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set t : ℝ := x / j with htdef
  set u : ℝ := x / m with hudef
  have ht0 : 0 < t := div_pos hx hj0
  have hu0 : 0 < u := div_pos hx hm0
  have hu1 : u < 1 := by rw [hudef, div_lt_one hm0]; exact hb
  have e1 : (j:ℝ) + x = j * (1 + t) := by rw [htdef]; field_simp
  have e2 : (m:ℝ) - x = m * (1 - u) := by rw [hudef]; field_simp
  have hL : x * (((j:ℝ)+x)^j * ((j:ℝ)+x)⁻¹) * ((m:ℝ) - x)^m / ((j:ℝ)^j * (m:ℝ)^m)
      = x / j * (1 + t)⁻¹ * ((1 + t)^j * (1 - u)^m) := by
    rw [e1, e2, mul_pow, mul_pow]
    have : (1 + t) ≠ 0 := by positivity
    field_simp
  rw [hL]
  have hxt : x / j = t := rfl
  rw [hxt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (1 + t)^j = exp (j * Real.log (1 + t)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have h2 : (1 - u)^m = exp (m * Real.log (1 - u)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [h1, h2, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have k := key_log u hu0.le hu1
  have k2 : (m:ℝ) * Real.log (1 - u) ≤ -((m:ℝ) * (u + u ^ 2 / (2 * (1 - 2 * u / 3)))) := by
    have := mul_le_mul_of_nonneg_left k hm0.le
    linarith
  have h3 : (j:ℝ) * Real.log (1 + t) = j * (t - t ^ 2 / (2 * (1 + 2 * t / 3))) - j * phi t := by
    unfold phi; ring
  have hjm : (0:ℝ) < (j:ℝ) + 2 * x / 3 := by positivity
  have hmm : (0:ℝ) < (m:ℝ) - 2 * x / 3 := by linarith
  have h4 : (j:ℝ) * (t - t ^ 2 / (2 * (1 + 2 * t / 3))) - ((m:ℝ) * (u + u ^ 2 / (2 * (1 - 2 * u / 3))))
      = -(x^2 / 2 * (1 / ((j:ℝ) + 2 * x / 3) + 1 / ((m:ℝ) - 2 * x / 3))) := by
    have a1 : (1 + 2 * t / 3) = ((j:ℝ) + 2 * x / 3) / j := by rw [htdef]; field_simp
    have a2 : (1 - 2 * u / 3) = ((m:ℝ) - 2 * x / 3) / m := by rw [hudef]; field_simp
    rw [a1, a2, htdef, hudef]
    field_simp
    ring
  linarith

lemma sqrt_alg (n j m l : ℝ) (hn : 0 < n) (hj : 0 < j) (hm : 0 < m) :
    (1 / n) * √(n / m) * (n / j * √(n / j)) * (l / √(2 * π)) = l * √n / j * √(n / (2 * π * j * m)) := by
  have hp : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have e : √(n / (2 * π * j * m)) = √n / (√(2 * π) * √j * √m) := by
    rw [Real.sqrt_div hn.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [e, Real.sqrt_div hn.le, Real.sqrt_div hn.le]
  have hn2 := Real.sq_sqrt hn.le
  have hj2 := Real.sq_sqrt hj.le
  have hm2 := Real.sq_sqrt hm.le
  have a0 : 0 < √n := Real.sqrt_pos.2 hn
  have b0 : 0 < √j := Real.sqrt_pos.2 hj
  have c0 : 0 < √m := Real.sqrt_pos.2 hm
  generalize √n = A at *
  generalize √j = J at *
  generalize √m = M at *
  generalize √(2 * π) = P at *
  subst hn2 hj2 hm2
  field_simp

lemma main_aux (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (hl : 0 < l) (j : ℕ) (hj1 : 1 ≤ j)
    (hj : (j : ℝ) < n - l * Real.sqrt n) :
    let ε := l / Real.sqrt n
    let s := 2 * ε / 3 + (j : ℝ) / n
    let s' := 1 - s
    let t := ε / (s - 2 * ε / 3)
    smirnovP l n j ≤ (1 / (n : ℝ)) * (1 + 2 * ε / (3 * s')) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-1 / (12 * (j : ℝ) + 1)) * Real.exp (-((n : ℝ) * ε * phi t / t) + psi t) *
      csakiDensity l s := by
  intro ε s s' t
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt n := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = l * Real.sqrt n := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 hn0
  have ha2 : a^2 = n := by rw [ha]; exact Real.sq_sqrt hn0.le
  have hxa : x = l * a := by rw [hxdef, ha]
  have hx0 : 0 < x := by rw [hxa]; positivity
  rw [← hxdef] at hj
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj1
  have hjn : j < n := by
    have : (j:ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨m, hmdef⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hnR : (n:ℝ) = j + m := by rw [hmdef]; push_cast; ring
  have hmR : (m:ℝ) = n - j := by rw [hnR]; ring
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hb : x < m := by rw [hmR]; linarith
  have hε : ε = x / n := by
    show l / Real.sqrt n = x / n
    rw [← ha, hxa, ← ha2]; field_simp
  have hs : s = ((j:ℝ) + 2*x/3)/n := by
    show 2*ε/3 + j/n = _
    rw [hε]; field_simp; ring
  have hs' : s' = ((m:ℝ) - 2*x/3)/n := by
    show 1 - s = _
    rw [hs, hmR]; field_simp; ring
  have ht : t = x / j := by
    show ε / (s - 2*ε/3) = _
    have : s - 2*ε/3 = j/n := by show 2*ε/3 + j/n - 2*ε/3 = _; ring
    rw [this, hε]; field_simp
  have hj_x : (0:ℝ) < (j:ℝ) + 2*x/3 := by positivity
  have hm_x : (0:ℝ) < (m:ℝ) - 2*x/3 := by linarith
  have hspos : 0 < s := by rw [hs]; positivity
  have hs'pos : 0 < s' := by rw [hs']; exact div_pos hm_x hn0
  have ht0 : 0 < t := by rw [ht]; positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  -- the Smirnov expression
  have hP : smirnovP l n j = x * (((j:ℝ)+x)^j * ((j:ℝ)+x)⁻¹) * ((m:ℝ) - x)^m * ((n:ℝ)^n)⁻¹ * (n.choose j) := by
    unfold smirnovP
    rw [← hxdef, zpow_sub_one₀ (by positivity), zpow_natCast]
    have e1 : (n:ℝ) - j - x = (m:ℝ) - x := by rw [hmR]
    have e2 : n - j = m := by omega
    rw [e1, e2]
  have hC : ((n.choose j : ℕ) : ℝ) ≤ √((n:ℝ) / (2 * π * j * m)) * ((n:ℝ)^n / ((j:ℝ)^j * (m:ℝ)^m))
      * exp (-(1 / (12 * (j:ℝ) + 1))) := by
    have := choose_bd j m hj1 hm1
    rw [← hmdef, ← hnR] at this
    exact this
  have hnn : ((n:ℝ)^n) ≠ 0 := by positivity
  have hcore := core x j m hj1 hm1 hx0 hb
  set D : ℝ := x^2 / 2 * (1 / ((j:ℝ) + 2 * x / 3) + 1 / ((m:ℝ) - 2 * x / 3)) with hD
  set φ0 : ℝ := phi (x / j) with hφ0
  have step1 : smirnovP l n j ≤
      (x * (((j:ℝ)+x)^j * ((j:ℝ)+x)⁻¹) * ((m:ℝ) - x)^m / ((j:ℝ)^j * (m:ℝ)^m)) *
        √((n:ℝ) / (2 * π * j * m)) * exp (-(1 / (12 * (j:ℝ) + 1))) := by
    rw [hP]
    calc _ ≤ x * (((j:ℝ)+x)^j * ((j:ℝ)+x)⁻¹) * ((m:ℝ) - x)^m * ((n:ℝ)^n)⁻¹ *
          (√((n:ℝ) / (2 * π * j * m)) * ((n:ℝ)^n / ((j:ℝ)^j * (m:ℝ)^m)) * exp (-(1 / (12 * (j:ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hC (by
            have : (0:ℝ) < (j:ℝ) + x := by positivity
            have : (0:ℝ) < (m:ℝ) - x := by linarith
            positivity)
      _ = _ := by field_simp
  have step2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcore
    (Real.sqrt_nonneg ((n:ℝ) / (2 * π * j * m)))) (Real.exp_pos (-(1 / (12 * (j:ℝ) + 1)))).le
  refine step1.trans (step2.trans (le_of_eq ?_))
  -- rewriting the right side
  have X1 : (n:ℝ) * ε * phi t / t = (j:ℝ) * φ0 := by
    rw [hε, ht, hφ0]
    field_simp
  have X2 : exp (-((j:ℝ) * φ0) + psi t) = exp (-((j:ℝ) * φ0)) * ((1 + t)⁻¹ * (1 + 2 * t / 3) ^ (3/2 : ℝ)) := by
    unfold psi
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_add, Real.exp_add, Real.exp_neg (Real.log (1 + t)),
      Real.exp_log (by positivity), mul_comm (3/2 : ℝ)]
  have X3 : exp (-(l ^ 2) / (2 * s * s')) = exp (-D) := by
    congr 1
    have hl2 : l^2 = x^2 / n := by rw [hxa, ← ha2]; field_simp
    rw [hl2, hs, hs', hD, hnR]
    have : (j:ℝ) + m ≠ 0 := by positivity
    have : (j:ℝ) + 2*x/3 ≠ 0 := hj_x.ne'
    have : (m:ℝ) - 2*x/3 ≠ 0 := hm_x.ne'
    have hmx : (m:ℝ) * 3 - x * 2 ≠ 0 := by intro h; linarith
    field_simp
    ring
  have Y : (1 + 2 * ε / (3 * s')) ^ (-(1 / 2 : ℝ)) * s' ^ (-(1 / 2 : ℝ)) = √((n:ℝ) / m) := by
    rw [← Real.mul_rpow (by positivity) hs'pos.le]
    have : (1 + 2 * ε / (3 * s')) * s' = (m:ℝ) / n := by
      have hmx : (m:ℝ) * 3 - x * 2 ≠ 0 := by intro h; linarith
      have hmx2 : (m:ℝ) - 2 * x / 3 ≠ 0 := hm_x.ne'
      have hnn0 : (n:ℝ) ≠ 0 := hn0.ne'
      have e0 : (1 + 2 * ε / (3 * s')) * s' = s' + 2 * ε / 3 := by
        have := hs'pos.ne'
        field_simp
      rw [e0, hε, hs']
      field_simp
      ring
    rw [this, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
  have Z : (1 + 2 * t / 3) ^ (3/2 : ℝ) * s ^ (-(3 / 2 : ℝ)) = (n:ℝ) / j * √((n:ℝ) / j) := by
    rw [Real.rpow_neg hspos.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hspos.le]
    have : (1 + 2 * t / 3) / s = (n:ℝ) / j := by
      rw [ht, hs]
      field_simp
    rw [this, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  unfold csakiDensity
  rw [X1, X2, X3, show (-1 : ℝ) / (12 * (j:ℝ) + 1) = -(1 / (12 * (j:ℝ) + 1)) by ring]
  have Y' : (1 + 2 * ε / (3 * s')) ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (-(1 / 2 : ℝ)) = √((n:ℝ) / m) := Y
  have hsq := sqrt_alg n j m l hn0 hj0 hm0
  rw [← hxdef] at hsq
  rw [sub_eq_add_neg, Real.exp_add]
  have R : 1 / (n:ℝ) * (1 + 2 * ε / (3 * s')) ^ (-(1 / 2 : ℝ)) * rexp (-(1 / (12 * (j:ℝ) + 1))) *
      (rexp (-((j:ℝ) * φ0)) * ((1 + t)⁻¹ * (1 + 2 * t / 3) ^ (3/2 : ℝ))) *
      (l / √(2 * π) * s ^ (-(3 / 2 : ℝ)) * (1 - s) ^ (-(1 / 2 : ℝ)) * rexp (-D)) =
      (1 / (n:ℝ) * ((1 + 2 * ε / (3 * s')) ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (-(1 / 2 : ℝ))) *
        ((1 + 2 * t / 3) ^ (3/2 : ℝ) * s ^ (-(3 / 2 : ℝ))) * (l / √(2 * π))) *
      (rexp (-(1 / (12 * (j:ℝ) + 1))) * rexp (-((j:ℝ) * φ0)) * rexp (-D) * (1 + t)⁻¹) := by ring
  rw [R, Y', Z, hsq, ht]
  ring

end MassartDKW.Tight.M27

theorem solution (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (hl : 0 < l) (j : ℕ) (hj1 : 1 ≤ j)
    (hj : (j : ℝ) < n - l * Real.sqrt n) :
    let ε := l / Real.sqrt n
    let s := 2 * ε / 3 + (j : ℝ) / n
    let s' := 1 - s
    let t := ε / (s - 2 * ε / 3)
    MassartDKW.Tight.smirnovP l n j ≤ (1 / (n : ℝ)) * (1 + 2 * ε / (3 * s')) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-1 / (12 * (j : ℝ) + 1)) *
      Real.exp (-((n : ℝ) * ε * MassartDKW.Tight.phi t / t) + MassartDKW.Tight.psi t) *
      MassartDKW.Tight.csakiDensity l s :=
  MassartDKW.Tight.M27.main_aux n hn l hl j hj1 hj
