-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.hard_instance_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:50:06.826309+00:00
-- url     : https://prove2.me/submissions/2a9893e2-a15a-4e80-b71c-7e91c13ebc60

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance
section
open Real
namespace PARAMSAux
lemma exp_sub_one_le (κ : ℝ) : Real.exp κ - 1 ≤ κ * Real.exp κ := by
  have h := Real.add_one_le_exp (-κ)
  have h2 : (-κ + 1) * Real.exp κ ≤ Real.exp (-κ) * Real.exp κ :=
    mul_le_mul_of_nonneg_right h (Real.exp_pos κ).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith
lemma X_lower (α c₀ ε a₀ a₁ : ℝ) (hα : 0 < α) (hβ : 0 < |1 - α|) (hc₀ : 0 < c₀)
    (hε : 0 < ε) (hε16 : ε ≤ 1 / 16) (ha₀ : c₀ ≤ a₀)
    (hR : (2 + 4 * α) * Real.exp (|1 - α| / 2) * a₀ ≤ a₁) :
    (1 + 4 * α) * c₀ / (8 * |1 - α| * ε) ≤
      (a₁ - Real.exp (8 * |1 - α| * ε) * a₀) / (Real.exp (8 * |1 - α| * ε) - 1) := by
  set β := |1 - α|
  set κ := 8 * β * ε with hκ
  have hκpos : 0 < κ := by positivity
  have hE1 : 0 < Real.exp κ - 1 := by have := Real.add_one_lt_exp hκpos.ne'; linarith
  have hEle : Real.exp κ ≤ Real.exp (β / 2) := Real.exp_le_exp.mpr (by rw [hκ]; nlinarith)
  have hsub := exp_sub_one_le κ
  have ha₀pos : 0 < a₀ := lt_of_lt_of_le hc₀ ha₀
  have hEpos := Real.exp_pos κ
  rw [div_le_div_iff₀ hκpos hE1]
  have h0 : (2 + 4 * α) * Real.exp κ * a₀ ≤ (2 + 4 * α) * Real.exp (β / 2) * a₀ := by gcongr
  have h1 : (1 + 4 * α) * Real.exp κ * a₀ ≤ a₁ - Real.exp κ * a₀ := by linarith
  calc (1 + 4 * α) * c₀ * (Real.exp κ - 1) ≤ (1 + 4 * α) * c₀ * (κ * Real.exp κ) := by gcongr
    _ = κ * ((1 + 4 * α) * Real.exp κ * c₀) := by ring
    _ ≤ κ * ((1 + 4 * α) * Real.exp κ * a₀) := by gcongr
    _ ≤ κ * (a₁ - Real.exp κ * a₀) := by gcongr
    _ = (a₁ - Real.exp κ * a₀) * κ := by ring
lemma t_facts (α m s μ X t : ℝ) (hα : 0 < α) (hm : 1 ≤ m) (hs : 1 ≤ s) (hμ : 0 < μ)
    (hX : 0 < X) (ht : t = (m * μ + m ^ (1 / α) * s ^ (1 - 1 / α) * X ^ (1 / α))⁻¹) :
    0 < t ∧ m * t * μ + t * (m ^ (1 / α) * s ^ (1 - 1 / α)) * X ^ (1 / α) = 1 := by
  have hm0 : 0 < m := by linarith
  have hs0 : 0 < s := by linarith
  have hden : 0 < m * μ + m ^ (1 / α) * s ^ (1 - 1 / α) * X ^ (1 / α) := by positivity
  refine ⟨by rw [ht]; exact inv_pos.mpr hden, ?_⟩
  rw [ht]
  have h := inv_mul_cancel₀ hden.ne'
  calc _ = (m * μ + m ^ (1 / α) * s ^ (1 - 1 / α) * X ^ (1 / α))⁻¹ *
        (m * μ + m ^ (1 / α) * s ^ (1 - 1 / α) * X ^ (1 / α)) := by ring
    _ = 1 := h
lemma level_identity (α m s μ X t : ℝ) (hα : 0 < α) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hX : 0 < X) (ht : 0 < t)
    (hid : m * t * μ + t * (m ^ (1 / α) * s ^ (1 - 1 / α)) * X ^ (1 / α) = 1) :
    s ^ (1 - α) * (1 - m * t * μ) ^ α = m * t ^ α * X := by
  have hm0 : 0 < m := by linarith
  have hs0 : 0 < s := by linarith
  have h1 : 1 - m * t * μ = t * (m ^ (1 / α) * s ^ (1 - 1 / α)) * X ^ (1 / α) := by linarith
  rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ht.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  have e1 : (m ^ (1 / α)) ^ α = m := by
    rw [one_div, Real.rpow_inv_rpow hm0.le hα.ne']
  have e2 : (X ^ (1 / α)) ^ α = X := by
    rw [one_div, Real.rpow_inv_rpow hX.le hα.ne']
  have e3 : (s ^ (1 - 1 / α)) ^ α = s ^ (α - 1) := by
    rw [← Real.rpow_mul hs0.le]; congr 1; field_simp
  have e4 : s ^ (1 - α) * s ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hs0]; simp
  rw [e1, e2, e3]
  calc s ^ (1 - α) * (t ^ α * (m * s ^ (α - 1)) * X)
      = (s ^ (1 - α) * s ^ (α - 1)) * (m * t ^ α * X) := by ring
    _ = m * t ^ α * X := by rw [e4, one_mul]
lemma gap (α m s t μ a₀ a₁ X ε : ℝ) (hα1 : α ≠ 1) (hε : 0 < ε) (hm : 0 < m) (ht : 0 < t)
    (ha₀ : 0 < a₀) (hX : 0 < X)
    (hlev : s ^ (1 - α) * (1 - m * t * μ) ^ α = m * t ^ α * X)
    (hXdef : (Real.exp (8 * |1 - α| * ε) - 1) * X = a₁ - Real.exp (8 * |1 - α| * ε) * a₀) :
    4 * ε < |Real.log (m * t ^ α * a₀ + s ^ (1 - α) * (1 - m * t * μ) ^ α) / (1 - α) -
      Real.log (m * t ^ α * a₁ + s ^ (1 - α) * (1 - m * t * μ) ^ α) / (1 - α)| := by
  rw [hlev]
  set κ := 8 * |1 - α| * ε with hκ
  have hβ : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
  have hκpos : 0 < κ := by positivity
  have h1 : m * t ^ α * a₁ + m * t ^ α * X = Real.exp κ * (m * t ^ α * a₀ + m * t ^ α * X) := by
    linear_combination (-(m * t ^ α)) * hXdef
  have hpos : 0 < m * t ^ α * a₀ + m * t ^ α * X := by positivity
  rw [h1, Real.log_mul (Real.exp_pos κ).ne' hpos.ne', Real.log_exp]
  set L := Real.log (m * t ^ α * a₀ + m * t ^ α * X)
  have h1α : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  have h2 : L / (1 - α) - (κ + L) / (1 - α) = -(κ / (1 - α)) := by field_simp; ring
  rw [h2, abs_neg, abs_div, abs_of_pos hκpos, hκ]
  have : 8 * |1 - α| * ε / |1 - α| = 8 * ε := by field_simp
  rw [this]; linarith
lemma Y_le (α ε k₂ X Y : ℝ) (hα : 0 < α) (hε : 0 < ε) (hk : 0 < k₂) (hX : k₂ / ε ≤ X)
    (hY : 0 ≤ Y) (hYD : Y * X ^ (1 / α) ≤ 1) : Y ≤ ε ^ (1 / α) / k₂ ^ (1 / α) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hD : (k₂ / ε) ^ (1 / α) ≤ X ^ (1 / α) :=
    Real.rpow_le_rpow (by positivity) hX (by positivity)
  rw [Real.div_rpow hk.le hε.le] at hD
  have hDpos : 0 < X ^ (1 / α) := by positivity
  have h1 : Y ≤ 1 / X ^ (1 / α) := by rw [le_div_iff₀ hDpos]; exact hYD
  calc Y ≤ 1 / X ^ (1 / α) := h1
    _ ≤ 1 / (k₂ ^ (1 / α) / ε ^ (1 / α)) := one_div_le_one_div_of_le (by positivity) hD
    _ = ε ^ (1 / α) / k₂ ^ (1 / α) := by rw [one_div_div]
lemma T1_le (α m s t ε k₂ : ℝ) (hα : 0 < α) (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 0 < t)
    (hε : 0 < ε) (hk : 0 < k₂)
    (hY : t * (m ^ (1 / α) * s ^ (1 - 1 / α)) ≤ ε ^ (1 / α) / k₂ ^ (1 / α)) :
    m * t ^ (2 * α) / (s ^ (2 - 2 * α) * ε ^ 2) ≤ 1 / (k₂ ^ 2 * m) := by
  have hm0 : 0 < m := by linarith
  have hs0 : 0 < s := by linarith
  have hY2 := Real.rpow_le_rpow (by positivity) hY (by positivity : (0:ℝ) ≤ 2 * α)
  have ex : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / α)) ^ (2 * α) = x ^ 2 := by
    intro x hx
    rw [← Real.rpow_mul hx]
    have : 1 / α * (2 * α) = (2 : ℕ) := by field_simp; norm_num
    rw [this, Real.rpow_natCast]
  rw [Real.div_rpow (by positivity) (by positivity), ex ε hε.le, ex k₂ hk.le,
    Real.mul_rpow ht.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ex m hm0.le, ← Real.rpow_mul hs0.le] at hY2
  have e : (1 - 1 / α) * (2 * α) = -(2 - 2 * α) := by field_simp; ring
  rw [e, Real.rpow_neg hs0.le] at hY2
  set S := s ^ (2 - 2 * α)
  set A := t ^ (2 * α)
  have hS : 0 < S := by positivity
  have hA : 0 ≤ A := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : A * m ^ 2 * k₂ ^ 2 ≤ ε ^ 2 * S := by
    have := mul_le_mul_of_nonneg_right hY2 (by positivity : (0:ℝ) ≤ S * k₂ ^ 2)
    have e2 : A * (m ^ 2 * S⁻¹) * (S * k₂ ^ 2) = A * m ^ 2 * k₂ ^ 2 := by field_simp
    have e3 : ε ^ 2 / k₂ ^ 2 * (S * k₂ ^ 2) = ε ^ 2 * S := by field_simp
    rw [e2, e3] at this; exact this
  nlinarith
lemma mt2_le (c₀ μ t m : ℝ) (hc₀ : 0 < c₀) (hμ : c₀ ≤ μ) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hmc : 768 ≤ m * c₀ ^ 2) (hmtμ : m * t * μ ≤ 1 / 5) : m * t ^ 2 ≤ 1 / 19200 := by
  have h0 : 0 ≤ m * t * μ := by have : 0 < μ := by linarith
                                positivity
  have h1 : (m * t * μ) ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ h0 hmtμ 2
  have hx : 0 ≤ m * t ^ 2 := by positivity
  have h2 : m * t ^ 2 * (m * c₀ ^ 2) ≤ m * t ^ 2 * (m * μ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hx
    apply mul_le_mul_of_nonneg_left _ hm
    exact pow_le_pow_left₀ hc₀.le hμ 2
  have h3 : m * t ^ 2 * (m * μ ^ 2) = (m * t * μ) ^ 2 := by ring
  have h4 : m * t ^ 2 * 768 ≤ m * t ^ 2 * (m * c₀ ^ 2) := mul_le_mul_of_nonneg_left hmc hx
  nlinarith
lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]
  have := Real.exp_one_lt_d9
  have := Real.exp_pos 1
  nlinarith
lemma tv_core (c₀ μ t M d m : ℝ) (Kn : ℕ) (hc₀ : 0 < c₀) (hμ : c₀ ≤ μ) (ht : 0 ≤ t)
    (hM : 0 ≤ M) (hd3 : 3 ≤ d) (hm1 : 1 ≤ m) (hmd : m ≤ d) (hmc : 768 ≤ m * c₀ ^ 2)
    (hK : 4 * Real.log d ≤ Kn) (hlog : 160 ≤ c₀ * Real.log d)
    (hmtμ : m * t * μ ≤ 1 / 5) (hMtK : M * t * Kn ≤ 1 / (16 * Real.exp 1)) :
    4 * (24 * m * t ^ 2 + 2 * Real.sqrt (M * m * t ^ 2)) +
      2 * m * (2 * Real.exp 1 * M * t * Kn) ^ Kn ≤ 1 / 10 := by
  have hm0 : 0 ≤ m := by linarith
  have hP1 := mt2_le c₀ μ t m hc₀ hμ ht hm0 hmc hmtμ
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hepos := Real.exp_pos 1
  have hmtc : m * t * c₀ ≤ 1 / 5 := by
    have : m * t * c₀ ≤ m * t * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have hK' : 640 ≤ c₀ * Kn := by nlinarith
  set y := M * m * t ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hMtK0 : 0 ≤ M * t * Kn := by positivity
  have h5 : y * (c₀ * Kn) = (M * t * Kn) * (m * t * c₀) := by rw [hy]; ring
  have h6 : (M * t * Kn) * (m * t * c₀) ≤ 1 / (16 * Real.exp 1) * (1 / 5) :=
    mul_le_mul hMtK hmtc (by positivity) (by positivity)
  have h7 : 1 / (16 * Real.exp 1) * (1 / 5) ≤ 1 / 160 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h8 : y * 640 ≤ y * (c₀ * Kn) := mul_le_mul_of_nonneg_left hK' hy0
  have hyle : y ≤ 1 / 102400 := by nlinarith
  have hsq : Real.sqrt y ≤ 1 / 320 := by
    calc Real.sqrt y ≤ Real.sqrt (1 / 102400) := Real.sqrt_le_sqrt hyle
      _ = 1 / 320 := by
        rw [show (1 / 102400 : ℝ) = (1 / 320) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase : 2 * Real.exp 1 * M * t * Kn ≤ 1 / 8 := by
    have : 2 * Real.exp 1 * M * t * Kn = 2 * Real.exp 1 * (M * t * Kn) := by ring
    rw [this]
    calc 2 * Real.exp 1 * (M * t * Kn) ≤ 2 * Real.exp 1 * (1 / (16 * Real.exp 1)) := by gcongr
      _ = 1 / 8 := by field_simp; norm_num
  have hpow : (2 * Real.exp 1 * M * t * Kn) ^ Kn ≤ (1 / 8) ^ Kn :=
    pow_le_pow_left₀ (by positivity) hbase Kn
  have hd0 : 0 < d := by linarith
  have h8K : d ^ 8 ≤ (8 : ℝ) ^ Kn := by
    have a1 : (Real.exp 2) ^ Kn ≤ (8 : ℝ) ^ Kn :=
      pow_le_pow_left₀ (Real.exp_pos 2).le exp_two_le_eight Kn
    have a2 : Real.exp (Kn * 2) = (Real.exp 2) ^ Kn := Real.exp_nat_mul 2 Kn
    have a3 : Real.exp (((8 : ℕ) : ℝ) * Real.log d) = (Real.exp (Real.log d)) ^ 8 :=
      Real.exp_nat_mul (Real.log d) 8
    rw [Real.exp_log hd0] at a3
    have a4 : Real.exp (((8 : ℕ) : ℝ) * Real.log d) ≤ Real.exp (Kn * 2) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    linarith
  have h80 : 80 * d ≤ d ^ 8 := by
    have : (3 : ℝ) ^ 7 ≤ d ^ 7 := pow_le_pow_left₀ (by norm_num) hd3 7
    have e : d ^ 8 = d * d ^ 7 := by ring
    rw [e]; nlinarith
  have hP3 : m * (1 / 8) ^ Kn ≤ 1 / 80 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hP3' : 2 * m * (2 * Real.exp 1 * M * t * Kn) ^ Kn ≤ 2 * m * (1 / 8) ^ Kn :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  nlinarith
lemma rate_core (d' m' e L t K B k : ℝ) (hd' : 0 ≤ d') (hm' : 0 < m') (he : 0 < e)
    (hL : 0 < L) (ht : 0 ≤ t) (hK0 : 0 ≤ K) (hk : 0 < k) (hB : d' ≤ B * m')
    (hY : t * m' ≤ e / k) (hK : K ≤ 9 * L) : d' / (e * L) * t * K ≤ B * 9 / k := by
  have eq : d' / (e * L) * t * K = (d' / m') * ((t * m') / e) * (K / L) := by
    field_simp
  rw [eq]
  have h1 : d' / m' ≤ B := by rw [div_le_iff₀ hm']; exact hB
  have h2 : (t * m') / e ≤ 1 / k := by
    rw [div_le_iff₀ he]; calc t * m' ≤ e / k := hY
      _ = 1 / k * e := by ring
  have h3 : K / L ≤ 9 := by rw [div_le_iff₀ hL]; exact hK
  have hB0 : 0 ≤ B := le_trans (by positivity) h1
  calc (d' / m') * ((t * m') / e) * (K / L) ≤ B * (1 / k) * 9 := by
        apply mul_le_mul (mul_le_mul h1 h2 (by positivity) hB0) h3 (by positivity)
          (by positivity)
    _ = B * 9 / k := by ring
lemma T2_gt (α ε m d t k₁ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hm : 0 < m)
    (hd : 0 < d) (ht : 0 ≤ t) (hk : 0 < k₁) (hY : t * m ≤ ε ^ (1 / α) / k₁)
    (hrate : ε ^ (1 / α) ≤ d ^ (1 / α) * ε ^ 2) :
    m * t ^ 2 / ε ^ 2 ≤ d ^ (1 / α) / (k₁ ^ 2 * m) := by
  have he1 : ε ^ (1 / α) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have he0 : 0 ≤ ε ^ (1 / α) := by positivity
  have hY2 : (t * m) ^ 2 ≤ (ε ^ (1 / α) / k₁) ^ 2 := pow_le_pow_left₀ (by positivity) hY 2
  have h1 : (ε ^ (1 / α)) ^ 2 ≤ d ^ (1 / α) * ε ^ 2 := by nlinarith
  rw [div_pow] at hY2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (t * m) ^ 2 * k₁ ^ 2 ≤ (ε ^ (1 / α)) ^ 2 := by
    rwa [le_div_iff₀ (by positivity)] at hY2
  nlinarith
lemma T2_lt (α ε m t k₁ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (ht : 0 ≤ t) (hk : 0 < k₁) (hY : t * m ^ (1 / α) ≤ ε ^ (1 / α) / k₁) :
    m * t ^ 2 / ε ^ 2 ≤ 1 / (k₁ ^ 2 * m) := by
  have hm0 : 0 < m := by linarith
  have h1α : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  have hq : m ≤ m ^ (1 / α) := by
    calc m = m ^ (1 : ℝ) := (Real.rpow_one m).symm
      _ ≤ m ^ (1 / α) := Real.rpow_le_rpow_of_exponent_le hm h1α
  have he : ε ^ (1 / α) ≤ ε := by
    calc ε ^ (1 / α) ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε1 h1α
      _ = ε := Real.rpow_one ε
  have h2 : t * m ≤ ε / k₁ := by
    calc t * m ≤ t * m ^ (1 / α) := mul_le_mul_of_nonneg_left hq ht
      _ ≤ ε ^ (1 / α) / k₁ := hY
      _ ≤ ε / k₁ := by gcongr
  have h3 : (t * m) ^ 2 ≤ (ε / k₁) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [div_pow, le_div_iff₀ (by positivity)] at h3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
lemma mt_lt (α ε m t μ k₁ B : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (hk : 0 < k₁) (hμ : 0 ≤ μ) (hμ2 : μ ≤ 2)
    (hY : t * m ^ (1 / α) ≤ ε ^ (1 / α) / k₁) (hB : 10 / k₁ ≤ B)
    (hpow : B ≤ m ^ (1 / α - 1)) : m * t * μ ≤ 1 / 5 := by
  have hm0 : 0 < m := by linarith
  have he1 : ε ^ (1 / α) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have hq : m ^ (1 / α) = m * m ^ (1 / α - 1) := by
    rw [← Real.rpow_one_add' hm0.le (by simp [hα.ne']), add_sub_cancel]
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hr : 0 < m ^ (1 / α - 1) := by positivity
  rw [hq] at hY
  have h1 : t * m * m ^ (1 / α - 1) ≤ 1 / k₁ := by
    calc t * m * m ^ (1 / α - 1) = t * (m * m ^ (1 / α - 1)) := by ring
      _ ≤ ε ^ (1 / α) / k₁ := hY
      _ ≤ 1 / k₁ := by gcongr
  have h2 : t * m * (10 / k₁) ≤ 1 / k₁ := by
    calc t * m * (10 / k₁) ≤ t * m * m ^ (1 / α - 1) := by
          apply mul_le_mul_of_nonneg_left (le_trans hB hpow) (by positivity)
      _ ≤ 1 / k₁ := h1
  have h3 : t * m * 10 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 hk.le
    field_simp at this; linarith
  nlinarith
lemma eventually_d (B₁ B₂ B₃ γ : ℝ) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → B₁ ≤ (d : ℝ) ∧ B₂ ≤ Real.log d ∧ B₃ ≤ ((d : ℝ) / 3) ^ γ := by
  have h1 : ∀ᶠ d : ℕ in Filter.atTop, B₁ ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop B₁
  have h2 : ∀ᶠ d : ℕ in Filter.atTop, B₂ ≤ Real.log d :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B₂
  have h3 : ∀ᶠ d : ℕ in Filter.atTop, B₃ ≤ ((d : ℝ) / 3) ^ γ :=
    ((tendsto_rpow_atTop hγ).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 3))).eventually_ge_atTop B₃
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.and (h2.and h3))
  exact ⟨N, fun d hd => hN d hd⟩
end PARAMSAux
end
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger
namespace PARAMSAux
lemma rateBA_gt (α d ε : ℝ) (hα : 1 < α) (hd : 0 < d) (hε : 0 < ε) (hlog : 1 ≤ Real.log d)
    (h : d ^ (1 - 1 / α) / ε ^ 2 ≤ d / (ε ^ (1 / α) * Real.log d)) :
    ε ^ (1 / α) ≤ d ^ (1 / α) * ε ^ 2 := by
  have hr : 0 < d ^ (1 - 1 / α) := by positivity
  have he : 0 < ε ^ (1 / α) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hd' : d = d ^ (1 - 1 / α) * d ^ (1 / α) := by
    rw [← Real.rpow_add hd]; simp
  have h2 : d ^ (1 - 1 / α) * ε ^ (1 / α) ≤ d ^ (1 - 1 / α) * (d ^ (1 / α) * ε ^ 2) := by
    calc d ^ (1 - 1 / α) * ε ^ (1 / α) ≤ d ^ (1 - 1 / α) * (ε ^ (1 / α) * Real.log d) := by
          apply mul_le_mul_of_nonneg_left _ hr.le; nlinarith
      _ ≤ d * ε ^ 2 := h
      _ = d ^ (1 - 1 / α) * (d ^ (1 / α) * ε ^ 2) := by rw [← mul_assoc, ← hd']
  exact le_of_mul_le_mul_left h2 hr
lemma W_gt (α G W k₁ d m x B : ℝ) (hd : 0 < d) (hm : 0 < m) (hk : 0 < k₁) (hG : 0 ≤ G)
    (hW : 0 ≤ W) (hx : x ≤ d ^ (1 / α) / (k₁ ^ 2 * m)) (hdm : d ≤ 3 * m)
    (hB : 1200 * G * W / k₁ ^ 2 ≤ B) (hrB : B ≤ d ^ (1 - 1 / α)) :
    G * (W * x) ≤ 1 / 400 := by
  set r := d ^ (1 - 1 / α) with hrdef
  set q := d ^ (1 / α) with hqdef
  have hr : 0 < r := by positivity
  have hq : 0 < q := by positivity
  have hqr : q * r = d := by rw [hqdef, hrdef, ← Real.rpow_add hd]; simp
  have h1 : q / (k₁ ^ 2 * m) ≤ 3 / (k₁ ^ 2 * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : 1200 * G * W ≤ k₁ ^ 2 * r := by
    have := le_trans hB hrB; rw [div_le_iff₀ (by positivity)] at this; linarith
  have h3 : G * W * (3 / (k₁ ^ 2 * r)) ≤ 1 / 400 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hGW : 0 ≤ G * W := by positivity
  calc G * (W * x) = G * W * x := by ring
    _ ≤ G * W * (3 / (k₁ ^ 2 * r)) := mul_le_mul_of_nonneg_left (le_trans hx h1) hGW
    _ ≤ 1 / 400 := h3
lemma case_lt (α ε m t μ k₁ G W Λ d K : ℝ) (hα0 : 0 < α) (h : α < 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hm1 : 1 ≤ m) (ht : 0 < t) (hk₁pos : 0 < k₁) (hμpos : 0 < μ) (hμ2 : μ ≤ 2)
    (hGpos : 0 < G) (hWpos : 0 < W) (hd0 : 0 < d) (hdm : d ≤ 3 * m) (hK0 : 0 ≤ K)
    (hlog1 : 1 ≤ Real.log d) (hKhi : K ≤ 9 * Real.log d)
    (hΛ : Λ = 27 * (3 : ℝ) ^ (1 / α) / k₁)
    (hY' : t * m ^ (1 / α) ≤ ε ^ (1 / α) / k₁)
    (hB3 : 10 / k₁ + 1200 * G * W / k₁ ^ 2 + 1 ≤ (d / 3) ^ |1 - 1 / α|)
    (hmB : 400 * G * W / k₁ ^ 2 ≤ m) :
    m * t * μ ≤ 1 / 5 ∧ d ^ (1 / α) / (ε ^ (1 / α) * Real.log d) * t * K ≤ Λ ∧
      G * (W * (m * t ^ 2 / ε ^ 2)) ≤ 1 / 400 := by
  have hm0 : 0 < m := by linarith
  have h1α : 1 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
  have hγe : |1 - 1 / α| = 1 / α - 1 := by rw [abs_of_neg (by linarith)]; ring
  have hpow : 10 / k₁ + 1200 * G * W / k₁ ^ 2 + 1 ≤ m ^ (1 / α - 1) := by
    rw [hγe] at hB3
    exact le_trans hB3 (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
  have hB10 : 10 / k₁ ≤ 10 / k₁ + 1200 * G * W / k₁ ^ 2 + 1 := by
    have : 0 ≤ 1200 * G * W / k₁ ^ 2 := by positivity
    linarith
  refine ⟨mt_lt α ε m t μ k₁ _ hε hε1 hα0 hm1 ht.le hk₁pos hμpos.le hμ2 hY' hB10 hpow, ?_, ?_⟩
  · have hB : d ^ (1 / α) ≤ (3 : ℝ) ^ (1 / α) * m ^ (1 / α) := by
      rw [← Real.mul_rpow (by norm_num) hm0.le]
      exact Real.rpow_le_rpow hd0.le hdm (by positivity)
    have := rate_core _ _ _ _ t K _ k₁ (by positivity) (by positivity)
      (by positivity) (by linarith) ht.le hK0 hk₁pos hB hY' hKhi
    calc _ ≤ (3 : ℝ) ^ (1 / α) * 9 / k₁ := this
      _ ≤ Λ := by
        rw [hΛ]; apply div_le_div_of_nonneg_right _ hk₁pos.le
        have : 0 ≤ (3 : ℝ) ^ (1 / α) := by positivity
        linarith
  · have hT2 := T2_lt α ε m t k₁ hε hε1 hα0 h hm1 ht.le hk₁pos hY'
    rw [div_le_iff₀ (by positivity)] at hmB
    have hGW : 0 ≤ G * W := by positivity
    calc G * (W * (m * t ^ 2 / ε ^ 2)) = G * W * (m * t ^ 2 / ε ^ 2) := by ring
      _ ≤ G * W * (1 / (k₁ ^ 2 * m)) := mul_le_mul_of_nonneg_left hT2 hGW
      _ ≤ 1 / 400 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
lemma case_gt (α ε m t μ k₁ k₂ G W Λ d K X : ℝ) (hα0 : 0 < α) (h : 1 < α) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hm0 : 0 < m) (ht : 0 < t) (hk₂pos : 0 < k₂) (hk₁pos : 0 < k₁)
    (hμpos : 0 < μ) (hμ2 : μ ≤ 2)
    (hGpos : 0 < G) (hWpos : 0 < W) (hd0 : 0 < d) (hdm : d ≤ 3 * m) (hK0 : 0 ≤ K)
    (hlog1 : 1 ≤ Real.log d) (hKhi : K ≤ 9 * Real.log d)
    (hΛ : Λ = 27 * (3 : ℝ) ^ (1 / α) / k₁)
    (hY : t * m ≤ ε ^ (1 / α) / k₁) (hid : m * t * μ + t * m * X ^ (1 / α) = 1)
    (hεk : ε ≤ k₂ / (8 : ℝ) ^ α) (hXlow : k₂ / ε ≤ X)
    (hB3 : 10 / k₁ + 1200 * G * W / k₁ ^ 2 + 1 ≤ (d / 3) ^ |1 - 1 / α|)
    (hrate : ε ^ (1 / α) ≤ d ^ (1 / α) * ε ^ 2) :
    m * t * μ ≤ 1 / 5 ∧ d / (ε ^ (1 / α) * Real.log d) * t * K ≤ Λ ∧
      G * (W * (m * t ^ 2 / ε ^ 2)) ≤ 1 / 400 := by
  have hlt1 : 1 / α < 1 := by rw [div_lt_iff₀ hα0]; linarith
  have hγe : |1 - 1 / α| = 1 - 1 / α := abs_of_pos (by linarith)
  have hD : 8 ≤ X ^ (1 / α) := by
    have h1 : (8 : ℝ) ^ α ≤ k₂ / ε := by
      rw [le_div_iff₀ hε]; rw [le_div_iff₀ (by positivity)] at hεk; linarith
    have h2 : ((8 : ℝ) ^ α) ^ (1 / α) ≤ X ^ (1 / α) :=
      Real.rpow_le_rpow (by positivity) (le_trans h1 hXlow) (by positivity)
    rw [one_div, Real.rpow_rpow_inv (by norm_num) hα0.ne'] at h2
    rw [one_div]; exact h2
  have htm : 0 ≤ t * m := by positivity
  refine ⟨by nlinarith, ?_, ?_⟩
  · have := rate_core d m _ _ t K 3 k₁ hd0.le hm0
      (by positivity) (by linarith) ht.le hK0 hk₁pos hdm hY hKhi
    calc _ ≤ 3 * 9 / k₁ := this
      _ ≤ Λ := by
        rw [hΛ]; apply div_le_div_of_nonneg_right _ hk₁pos.le
        have : 1 ≤ (3 : ℝ) ^ (1 / α) := Real.one_le_rpow (by norm_num) (by positivity)
        linarith
  · have hT2 := T2_gt α ε m d t k₁ hε hε1 hα0 hm0 hd0 ht.le hk₁pos hY hrate
    have hrB : 10 / k₁ + 1200 * G * W / k₁ ^ 2 + 1 ≤ d ^ (1 - 1 / α) := by
      rw [hγe] at hB3
      exact le_trans hB3 (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
    have hB' : 1200 * G * W / k₁ ^ 2 ≤ 10 / k₁ + 1200 * G * W / k₁ ^ 2 + 1 := by
      have : 0 ≤ 10 / k₁ := by positivity
      linarith
    exact W_gt α G W k₁ d m _ _ hd0 hm0 hk₁pos hGpos.le hWpos.le hT2 hdm hB' hrB
end PARAMSAux
set_option maxHeartbeats 1000000 in
theorem solution (α : ℝ) (hα : NonintegerOrder α) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (1 < α → rateB α d ε ≤ rateA α d ε) →
      ∀ M : ℝ, 0 ≤ M → M ≤ c * rateA α d ε →
      ∀ μ a₀ a₁ : ℝ, c₀ ≤ μ → μ ≤ 2 → c₀ ≤ a₀ → a₁ ≤ 2 → hardRatio α * a₀ ≤ a₁ →
        0 < hardT α d ε μ a₀ a₁ ∧ 1 ≤ hardS α d ∧ hardM α d + hardS α d ≤ d ∧ 2 ≤ hardK d ∧
        4 / 5 ≤ 1 - hardM α d * hardT α d ε μ a₀ a₁ * μ ∧
        2 * Real.exp 1 * M * hardT α d ε μ a₀ a₁ * hardK d < 1 ∧
        tvBound (hardM α d) (hardK d) (hardT α d ε μ a₀ a₁) M ≤ 1 / 10 ∧
        concBound α (hardM α d) (hardS α d) (hardT α d ε μ a₀ a₁) ε ≤ 1 / 100 ∧
        4 * ε < |hardLevel α (hardM α d) (hardS α d) (hardT α d ε μ a₀ a₁) μ a₀ -
          hardLevel α (hardM α d) (hardS α d) (hardT α d ε μ a₀ a₁) μ a₁| := by
  have hα0 : 0 < α := hα.1
  have hα1 : α ≠ 1 := by have := hα.2 1; simpa using this
  have hβ : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℝ, k₂ = (1 + 4 * α) * c₀ / (8 * |1 - α|) := ⟨_, rfl⟩
  have hk₂pos : 0 < k₂ := by rw [hk₂]; positivity
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ = k₂ ^ (1 / α) := ⟨_, rfl⟩
  have hk₁pos : 0 < k₁ := by rw [hk₁]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 4 * Real.rpow (5 / 4) (2 * α) / (min |1 - α| 1 / 4) ^ 2 :=
    ⟨_, rfl⟩
  have hmin : 0 < min |1 - α| 1 := lt_min hβ one_pos
  have hGpos : 0 < G := by
    rw [hG]; apply div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
    exact pow_pos (div_pos hmin (by norm_num)) 2
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = α ^ 2 * Real.rpow 4 (max (1 - α) 0) := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    rw [hW]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 27 * (3 : ℝ) ^ (1 / α) / k₁ := ⟨_, rfl⟩
  have hΛpos : 0 < Λ := by rw [hΛ]; positivity
  have hγ : 0 < |1 - 1 / α| := by
    apply abs_pos.mpr; intro h; apply hα1; field_simp at h; linarith
  obtain ⟨N, hN⟩ := PARAMSAux.eventually_d
    (3 + 3 * (768 / c₀ ^ 2 + 400 * G / k₂ ^ 2 + 400 * G * W / k₁ ^ 2)) (1 + 160 / c₀)
    (10 / k₁ + 1200 * G * W / k₁ ^ 2 + 1) |1 - 1 / α| hγ
  have h8 : 0 < k₂ / (8 : ℝ) ^ α := by positivity
  refine ⟨1 / (16 * Real.exp 1 * Λ), by positivity, max N 3, le_trans (by norm_num) (le_max_right _ _),
    min (1 / 16) (k₂ / (8 : ℝ) ^ α), lt_min (by norm_num) h8, min_le_left _ _, ?_⟩
  intro d hd ε hε hεle hAB M hM0 hMc μ a₀ a₁ hμ hμ2 ha₀ ha₁ hR
  obtain ⟨hB1, hB2, hB3⟩ := hN d (le_trans (le_max_left _ _) hd)
  have hd3n : 3 ≤ d := le_trans (le_max_right _ _) hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3n
  have hd0 : (0 : ℝ) < d := by linarith
  have hpos1 : 0 ≤ 768 / c₀ ^ 2 + 400 * G / k₂ ^ 2 + 400 * G * W / k₁ ^ 2 := by positivity
  have hlog1 : 1 ≤ Real.log d := by have : 0 ≤ 160 / c₀ := by positivity
                                    linarith
  have hlogc : 160 ≤ c₀ * Real.log d := by
    have h1 : 160 / c₀ ≤ Real.log d := by have : 0 ≤ 160 / c₀ := by positivity
                                          linarith
    rw [div_le_iff₀ hc₀] at h1; linarith
  have hε16 : ε ≤ 1 / 16 := le_trans hεle (min_le_left _ _)
  have hεk : ε ≤ k₂ / (8 : ℝ) ^ α := le_trans hεle (min_le_right _ _)
  have hε1 : ε ≤ 1 := by linarith
  have hμpos : 0 < μ := by linarith
  have ha₀pos : 0 < a₀ := by linarith
  have hKe : (hardK d : ℝ) = (⌈4 * (1 + Real.log d)⌉₊ : ℝ) := by
    unfold hardK; rw [Real.log_mul (Real.exp_pos 1).ne' hd0.ne', Real.log_exp]
  have hKlo : 4 * Real.log d ≤ (hardK d : ℝ) := by
    have := Nat.le_ceil (4 * (1 + Real.log d))
    rw [hKe]; linarith
  have hKhi : (hardK d : ℝ) ≤ 9 * Real.log d := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * (1 + Real.log d) by linarith)
    rw [hKe]; linarith
  have hK2 : 2 ≤ hardK d := by
    have : (2 : ℝ) ≤ hardK d := by linarith
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ hardK d := by positivity
  have hR' : (2 + 4 * α) * Real.exp (|1 - α| / 2) * a₀ ≤ a₁ := by
    unfold hardRatio at hR; exact hR
  have hXl := PARAMSAux.X_lower α c₀ ε a₀ a₁ hα0 hβ hc₀ hε hε16 ha₀ hR'
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (a₁ - Real.exp (8 * |1 - α| * ε) * a₀) /
      (Real.exp (8 * |1 - α| * ε) - 1) := ⟨_, rfl⟩
  have hk2e : k₂ / ε = (1 + 4 * α) * c₀ / (8 * |1 - α| * ε) := by
    rw [hk₂]; field_simp
  have hXlow : k₂ / ε ≤ X := by rw [hk2e, hX]; exact hXl
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hXlow
  have hE1 : 0 < Real.exp (8 * |1 - α| * ε) - 1 := by
    have hx := mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hβ) hε
    have := Real.add_one_lt_exp hx.ne'; linarith
  have hXdef : (Real.exp (8 * |1 - α| * ε) - 1) * X = a₁ - Real.exp (8 * |1 - α| * ε) * a₀ := by
    rw [hX]; field_simp
  have hnat : 1 ≤ hardM α d ∧ 1 ≤ hardS α d ∧ hardM α d + hardS α d ≤ d ∧
      d ≤ 3 * hardM α d ∧ hardM α d ≤ d := by
    unfold hardM hardS; split_ifs <;> omega
  obtain ⟨hm1n, hs1n, hmsn, hdmn, hmdn⟩ := hnat
  have hm1 : (1 : ℝ) ≤ hardM α d := by exact_mod_cast hm1n
  have hs1 : (1 : ℝ) ≤ hardS α d := by exact_mod_cast hs1n
  have hdm : (d : ℝ) ≤ 3 * hardM α d := by exact_mod_cast hdmn
  have hmd : (hardM α d : ℝ) ≤ d := by exact_mod_cast hmdn
  have hm0 : (0 : ℝ) < hardM α d := by linarith
  have htdef : hardT α d ε μ a₀ a₁ = ((hardM α d : ℝ) * μ + (hardM α d : ℝ) ^ (1 / α) *
      (hardS α d : ℝ) ^ (1 - 1 / α) * X ^ (1 / α))⁻¹ := by
    rw [hX]; unfold hardT; simp only [Real.rpow_eq_pow]
  obtain ⟨htpos, hid⟩ := PARAMSAux.t_facts α _ _ μ X _ hα0 hm1 hs1 hμpos hXpos htdef
  set t := hardT α d ε μ a₀ a₁ with htt
  set m : ℝ := (hardM α d : ℝ) with hmm
  set s : ℝ := (hardS α d : ℝ) with hss
  set K : ℝ := (hardK d : ℝ) with hKK
  have hlev := PARAMSAux.level_identity α m s μ X t hα0 hm1 hs1 hXpos htpos hid
  have hmtμ0 : 0 ≤ m * t * μ := by positivity
  have hY : t * (m ^ (1 / α) * s ^ (1 - 1 / α)) ≤ ε ^ (1 / α) / k₁ := by
    rw [hk₁]
    exact PARAMSAux.Y_le α ε k₂ X _ hα0 hε hk₂pos hXlow (by positivity) (by linarith)
  have hT1 := PARAMSAux.T1_le α m s t ε k₂ hα0 hm1 hs1 htpos hε hk₂pos (by rw [← hk₁]; exact hY)
  have hcase : m * t * μ ≤ 1 / 5 ∧ rateA α d ε * t * K ≤ Λ ∧
      G * (W * (m * t ^ 2 / ε ^ 2)) ≤ 1 / 400 := by
    rcases lt_or_gt_of_ne hα1 with h | h
    · have hs : s = 1 := by rw [hss]; simp [hardS, h]
      have hY' : t * m ^ (1 / α) ≤ ε ^ (1 / α) / k₁ := by
        rw [hs, Real.one_rpow, mul_one] at hY; exact hY
      have h1α : 1 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
      have hrA : rateA α d ε = (d : ℝ) ^ (1 / α) / (ε ^ (1 / α) * Real.log d) := by
        unfold rateA; rw [max_eq_left h1α.le]; simp only [Real.rpow_eq_pow]
      have hmB : 400 * G * W / k₁ ^ 2 ≤ m := by
        have : 0 ≤ 768 / c₀ ^ 2 + 400 * G / k₂ ^ 2 := by positivity
        linarith
      rw [hrA]
      exact PARAMSAux.case_lt α ε m t μ k₁ G W Λ d K hα0 h hε hε1 hm1 htpos hk₁pos hμpos hμ2
        hGpos hWpos hd0 hdm hK0 hlog1 hKhi hΛ hY' hB3 hmB
    · have hnlt : ¬ α < 1 := not_lt.mpr h.le
      have hs : s = m := by rw [hss, hmm]; simp [hardS, hardM, hnlt]
      have hP : m ^ (1 / α) * s ^ (1 - 1 / α) = m := by
        rw [hs, ← Real.rpow_add hm0]; simp
      rw [hP] at hY hid
      have hle1 : 1 / α ≤ 1 := by rw [div_le_iff₀ hα0]; linarith
      have hγe : |1 - 1 / α| = 1 - 1 / α := abs_of_nonneg (by linarith)
      have hrA : rateA α d ε = (d : ℝ) / (ε ^ (1 / α) * Real.log d) := by
        unfold rateA
        rw [max_eq_right hle1]
        simp only [Real.rpow_eq_pow, Real.rpow_one]
      have hrate : ε ^ (1 / α) ≤ (d : ℝ) ^ (1 / α) * ε ^ 2 := by
        have hab := hAB h
        unfold rateA rateB at hab
        rw [max_eq_right hle1, hγe] at hab
        simp only [Real.rpow_eq_pow, Real.rpow_one] at hab
        exact PARAMSAux.rateBA_gt α d ε h hd0 hε hlog1 hab
      rw [hrA]
      exact PARAMSAux.case_gt α ε m t μ k₁ k₂ G W Λ d K X hα0 h hε hε1 hm0 htpos hk₂pos hk₁pos
        hμpos hμ2 hGpos hWpos hd0 hdm hK0 hlog1 hKhi hΛ hY hid hεk hXlow hB3 hrate
  obtain ⟨hmtμ, hrate, hWterm⟩ := hcase
  have hrA0 : 0 ≤ rateA α d ε := by
    unfold rateA; apply div_nonneg (Real.rpow_nonneg hd0.le _)
    exact mul_nonneg (Real.rpow_nonneg hε.le _) (by linarith)
  have hMtK : M * t * K ≤ 1 / (16 * Real.exp 1) := by
    have htK : 0 ≤ t * K := by positivity
    calc M * t * K = M * (t * K) := by ring
      _ ≤ (1 / (16 * Real.exp 1 * Λ) * rateA α d ε) * (t * K) :=
          mul_le_mul_of_nonneg_right hMc htK
      _ = 1 / (16 * Real.exp 1 * Λ) * (rateA α d ε * t * K) := by ring
      _ ≤ 1 / (16 * Real.exp 1 * Λ) * Λ := by gcongr
      _ = 1 / (16 * Real.exp 1) := by field_simp
  have hmc : 768 ≤ m * c₀ ^ 2 := by
    have : 768 / c₀ ^ 2 ≤ m := by
      have : 0 ≤ 400 * G / k₂ ^ 2 + 400 * G * W / k₁ ^ 2 := by positivity
      linarith
    rwa [div_le_iff₀ (by positivity)] at this
  refine ⟨htpos, hs1n, hmsn, hK2, by linarith, ?_, ?_, ?_, ?_⟩
  · have he := Real.exp_pos 1
    have : 2 * Real.exp 1 * M * t * K = 2 * Real.exp 1 * (M * t * K) := by ring
    rw [this]
    calc 2 * Real.exp 1 * (M * t * K) ≤ 2 * Real.exp 1 * (1 / (16 * Real.exp 1)) := by gcongr
      _ < 1 := by field_simp; norm_num
  · unfold tvBound
    exact PARAMSAux.tv_core c₀ μ t M d m (hardK d) hc₀ hμ htpos.le hM0 hd3 hm1 hmd hmc hKlo
      hlogc hmtμ hMtK
  · unfold concBound
    rw [← hG, ← hW]
    simp only [Real.rpow_eq_pow]
    have h24 : 24 * m * t ^ 2 ≤ 1 / 400 := by
      have := PARAMSAux.mt2_le c₀ μ t m hc₀ hμ htpos.le hm0.le hmc hmtμ; linarith
    have hGT1 : G * (m * t ^ (2 * α) / (s ^ (2 - 2 * α) * ε ^ 2)) ≤ 1 / 400 := by
      have hmB : 400 * G / k₂ ^ 2 ≤ m := by
        have : 0 ≤ 768 / c₀ ^ 2 + 400 * G * W / k₁ ^ 2 := by positivity
        linarith
      rw [div_le_iff₀ (by positivity)] at hmB
      calc G * (m * t ^ (2 * α) / (s ^ (2 - 2 * α) * ε ^ 2)) ≤ G * (1 / (k₂ ^ 2 * m)) := by
            gcongr
        _ ≤ 1 / 400 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e : W * m * t ^ 2 / ε ^ 2 = W * (m * t ^ 2 / ε ^ 2) := by ring
    rw [e, mul_add]
    linarith
  · unfold hardLevel
    simp only [Real.rpow_eq_pow]
    exact PARAMSAux.gap α m s t μ a₀ a₁ X ε hα1 hε hm0 htpos ha₀pos hXpos hlev hXdef
