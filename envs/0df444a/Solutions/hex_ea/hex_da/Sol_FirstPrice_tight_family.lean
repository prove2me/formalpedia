-- Prove2me | solution 1 for FirstPrice.tight_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:04:23.09501+00:00
-- url     : https://prove2.me/submissions/7006a038-b5a8-4433-87f9-cc00421b69d1

import Mathlib
import Definitions.hex_4e.hex_5c.Def_FirstPrice_ValueAuction
import Definitions.hex_c0.hex_2e.Def_ProcurementPoA_DeterministicCap_CapFormula
namespace TFAux
open Real
noncomputable def Dfun (t : ℝ) : ℝ := t ^ 2 * Real.exp (2 - 2 * t)
noncomputable def bfun (t : ℝ) : ℝ := 1 - Dfun t
noncomputable def phiL (t : ℝ) : ℝ := 1 - t * Real.exp (2 - 2 * t)
noncomputable def cc : ℝ := 4 * Real.exp (-2)
noncomputable def lam : ℝ := 1 - cc
lemma exp_sub_gt {t t' : ℝ} (ht : 1 ≤ t) (htt : t < t') : t' < t * Real.exp (t' - t) := by
  have h := Real.add_one_lt_exp (x := t' - t) (by linarith)
  nlinarith
lemma Dfun_strictAnti {t t' : ℝ} (ht : 1 ≤ t) (htt : t < t') : Dfun t' < Dfun t := by
  unfold Dfun
  have h1 := exp_sub_gt ht htt
  have he : Real.exp (2 - 2 * t) = Real.exp (2 - 2 * t') * Real.exp (t' - t) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [he]
  have hpos : 0 < Real.exp (2 - 2 * t') := Real.exp_pos _
  have : t' ^ 2 < (t * Real.exp (t' - t)) ^ 2 := by
    apply pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
  nlinarith
lemma Dfun_antiOn {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t') : Dfun t' ≤ Dfun t := by
  rcases eq_or_lt_of_le htt with h | h
  · rw [h]
  · exact (Dfun_strictAnti ht h).le
lemma bfun_strictMono {t t' : ℝ} (ht : 1 ≤ t) (htt : t < t') : bfun t < bfun t' := by
  unfold bfun; linarith [Dfun_strictAnti ht htt]
lemma bfun_mono {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t') : bfun t ≤ bfun t' := by
  unfold bfun; linarith [Dfun_antiOn ht htt]
lemma bfun_lt_iff {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) : bfun t < bfun s ↔ t < s := by
  constructor
  · intro h; by_contra h'; push Not at h'
    linarith [bfun_mono hs h']
  · intro h; exact bfun_strictMono ht h
lemma bfun_le_iff {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) : bfun t ≤ bfun s ↔ t ≤ s := by
  constructor
  · intro h; by_contra h'; push Not at h'
    linarith [bfun_strictMono hs h']
  · intro h; exact bfun_mono ht h
lemma phiL_strictMono {t t' : ℝ} (ht : 1 ≤ t) (htt : t < t') : phiL t < phiL t' := by
  unfold phiL
  have h1 := exp_sub_gt ht htt
  have h2 : Real.exp (t' - t) ≤ Real.exp (t' - t) ^ 2 := by
    have : 1 ≤ Real.exp (t' - t) := Real.one_le_exp (by linarith)
    nlinarith
  have he : Real.exp (2 - 2 * t) = Real.exp (2 - 2 * t') * Real.exp (t' - t) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [he]
  have hpos : 0 < Real.exp (2 - 2 * t') := Real.exp_pos _
  have : t' < t * Real.exp (t' - t) ^ 2 := by nlinarith
  nlinarith
lemma phiL_le_iff {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) : phiL t ≤ phiL s ↔ t ≤ s := by
  constructor
  · intro h; by_contra h'; push Not at h'
    linarith [phiL_strictMono hs h']
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (phiL_strictMono ht h).le
lemma Dfun_one : Dfun 1 = 1 := by unfold Dfun; norm_num
lemma Dfun_two : Dfun 2 = cc := by unfold Dfun cc; norm_num
lemma bfun_one : bfun 1 = 0 := by unfold bfun; rw [Dfun_one]; norm_num
lemma bfun_two : bfun 2 = lam := by unfold bfun lam; rw [Dfun_two]
lemma phiL_one : phiL 1 = 0 := by unfold phiL; norm_num
lemma phiL_two : phiL 2 = 1 - 2 * Real.exp (-2) := by unfold phiL; norm_num
lemma cc_pos : 0 < cc := by unfold cc; positivity
lemma cc_lt_one : cc < 1 := by
  unfold cc
  have : Real.exp 2 > 4 := by
    have := Real.add_one_lt_exp (x := (2:ℝ)) (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    have h3 := Real.exp_one_gt_d9
    nlinarith
  rw [Real.exp_neg]
  rw [mul_inv_lt_iff₀ (Real.exp_pos 2)]; linarith
lemma Dfun_mem {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) : cc ≤ Dfun t ∧ Dfun t ≤ 1 := by
  constructor
  · rw [← Dfun_two]; exact Dfun_antiOn ht.1 ht.2
  · rw [← Dfun_one]; exact Dfun_antiOn le_rfl ht.1
lemma Dfun_pos {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) : 0 < Dfun t :=
  lt_of_lt_of_le cc_pos (Dfun_mem ht).1
lemma bfun_mem {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) : 0 ≤ bfun t ∧ bfun t ≤ lam := by
  have := Dfun_mem ht; unfold bfun lam; constructor <;> linarith
lemma phiL_mem {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) :
    0 ≤ phiL t ∧ phiL t ≤ 1 - 2 * Real.exp (-2) := by
  constructor
  · rw [← phiL_one]; exact (phiL_le_iff le_rfl ht.1).2 ht.1
  · rw [← phiL_two]; exact (phiL_le_iff ht.1 (by norm_num)).2 ht.2
lemma bfun_le_phiL {t : ℝ} (ht : 1 ≤ t) : bfun t ≤ phiL t := by
  unfold bfun phiL Dfun
  have h0 : 0 < Real.exp (2 - 2 * t) := Real.exp_pos _
  have : t * Real.exp (2 - 2 * t) ≤ t ^ 2 * Real.exp (2 - 2 * t) := by
    apply mul_le_mul_of_nonneg_right _ h0.le; nlinarith
  linarith
lemma lam_lt_phiL_two : lam < 1 - 2 * Real.exp (-2) := by
  unfold lam cc; have := Real.exp_pos (-2); linarith
lemma continuous_Dfun : Continuous Dfun := by unfold Dfun; fun_prop
lemma continuous_bfun : Continuous bfun := by unfold bfun Dfun; fun_prop
lemma continuous_phiL : Continuous phiL := by unfold phiL; fun_prop
lemma low_ineq {s t0 : ℝ} (hs : s ∈ Set.Icc (1:ℝ) 2) (ht : t0 ∈ Set.Icc (1:ℝ) 2) :
    (phiL t0 - bfun s) * Real.exp (2 * s - 4) ≤ (phiL t0 - bfun t0) * Real.exp (2 * t0 - 4) := by
  unfold phiL bfun Dfun
  have e1 : Real.exp (2 - 2 * s) * Real.exp (2 * s - 4) = Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (2 - 2 * t0) * Real.exp (2 * s - 4) = Real.exp (-2) * Real.exp (s - t0) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (2 - 2 * t0) * Real.exp (2 * t0 - 4) = Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE := Real.add_one_le_exp (s - t0)
  have hE2 : (s - t0 + 1) ^ 2 ≤ Real.exp (s - t0) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith [hs.1, ht.2]) hE
  have hp := Real.exp_pos (-2)
  have key : s ^ 2 - t0 * Real.exp (s - t0) ^ 2 ≤ t0 ^ 2 - t0 := by
    nlinarith [ht.1, hs.1, sq_nonneg (s - t0)]
  have lhs : (1 - t0 * Real.exp (2 - 2 * t0) - (1 - s ^ 2 * Real.exp (2 - 2 * s))) * Real.exp (2 * s - 4)
      = Real.exp (-2) * (s ^ 2 - t0 * Real.exp (s - t0) ^ 2) := by
    have : (1 - t0 * Real.exp (2 - 2 * t0) - (1 - s ^ 2 * Real.exp (2 - 2 * s))) * Real.exp (2 * s - 4)
        = s ^ 2 * (Real.exp (2 - 2 * s) * Real.exp (2 * s - 4))
          - t0 * (Real.exp (2 - 2 * t0) * Real.exp (2 * s - 4)) := by ring
    rw [this, e1, e2]; ring
  have rhs : (1 - t0 * Real.exp (2 - 2 * t0) - (1 - t0 ^ 2 * Real.exp (2 - 2 * t0))) * Real.exp (2 * t0 - 4)
      = Real.exp (-2) * (t0 ^ 2 - t0) := by
    have : (1 - t0 * Real.exp (2 - 2 * t0) - (1 - t0 ^ 2 * Real.exp (2 - 2 * t0))) * Real.exp (2 * t0 - 4)
        = (t0 ^ 2 - t0) * (Real.exp (2 - 2 * t0) * Real.exp (2 * t0 - 4)) := by ring
    rw [this, e3]; ring
  rw [lhs, rhs]
  exact mul_le_mul_of_nonneg_left key hp.le
lemma high_ineq {x y C m n : ℝ} (hx : 0 < x) (hy : 0 < y) (hC : 0 < C) (hn : 1 < n)
    (hm : m = n / (n - 1)) :
    (x - y / n) * (C / x) ^ m ≤ (y - y / n) * (C / y) ^ m := by
  set r := x / y with hr
  have hrpos : 0 < r := div_pos hx hy
  have hn1 : 0 < n - 1 := by linarith
  have hm1 : 1 ≤ m := by rw [hm, le_div_iff₀ hn1]; linarith
  have hb := one_add_mul_self_le_rpow_one_add (s := r - 1) (by linarith) hm1
  simp only [add_sub_cancel] at hb
  have hCx : C / x = (C / y) / r := by rw [hr]; field_simp
  have hA : 0 ≤ C / y := (div_pos hC hy).le
  rw [hCx, Real.div_rpow hA hrpos.le]
  have hrm : 0 < r ^ m := Real.rpow_pos_of_pos hrpos m
  set A := (C / y) ^ m
  have hA' : 0 ≤ A := Real.rpow_nonneg hA m
  have key : x - y / n ≤ (y - y / n) * r ^ m := by
    have hxr : x = r * y := by rw [hr]; field_simp
    have h1 : (y - y / n) * (1 + m * (r - 1)) = x - y / n := by
      rw [hxr, hm]; field_simp; ring
    have h2 : 0 ≤ y - y / n := by
      have : y / n ≤ y := div_le_self hy.le (by linarith)
      linarith
    calc x - y / n = (y - y / n) * (1 + m * (r - 1)) := h1.symm
      _ ≤ (y - y / n) * r ^ m := mul_le_mul_of_nonneg_left hb h2
  rw [mul_div_assoc', div_le_iff₀ hrm]
  calc (x - y / n) * A ≤ ((y - y / n) * r ^ m) * A := mul_le_mul_of_nonneg_right key hA'
    _ = (y - y / n) * A * r ^ m := by ring
end TFAux
namespace TFAux
open MeasureTheory Filter Topology Set
noncomputable def clamp (t : ℝ) : ℝ := max 1 (min t 2)
lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (1:ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
lemma clamp_of_mem {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) : clamp t = t := by
  unfold clamp; rw [min_eq_left ht.2, max_eq_right ht.1]
lemma clamp_mono : Monotone clamp := fun a b h => max_le_max le_rfl (min_le_min h le_rfl)
lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop
lemma clamp_le_one {t : ℝ} (ht : t ≤ 1) : clamp t = 1 := by
  unfold clamp; apply max_eq_left; exact le_trans (min_le_left _ _) ht
lemma clamp_ge_two {t : ℝ} (ht : 2 ≤ t) : clamp t = 2 := by
  unfold clamp; rw [min_eq_right ht]; norm_num
structure Prof where
  g : ℝ → ℝ
  cont : ContinuousOn g (Icc 1 2)
  mono : MonotoneOn g (Icc 1 2)
  g1 : 0 ≤ g 1
  g2 : g 2 = 1
namespace Prof
variable (P : Prof)
noncomputable def F (t : ℝ) : ℝ := P.g (clamp t)
lemma F_cont : Continuous P.F := P.cont.comp_continuous continuous_clamp clamp_mem
lemma F_mono : Monotone P.F := fun a b h =>
  P.mono (clamp_mem a) (clamp_mem b) (clamp_mono h)
noncomputable def sf : StieltjesFunction ℝ :=
  ⟨P.F, P.F_mono, fun x => P.F_cont.continuousAt.continuousWithinAt⟩
lemma sf_apply (t : ℝ) : P.sf t = P.F t := rfl
lemma tendsto_bot : Tendsto P.sf atBot (𝓝 (P.g 1)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (1:ℝ)] with t ht
  rw [sf_apply]; unfold F; rw [clamp_le_one ht]
lemma tendsto_top : Tendsto P.sf atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  rw [sf_apply]; unfold F; rw [clamp_ge_two ht, P.g2]
noncomputable def mu : Measure ℝ := P.sf.measure + ENNReal.ofReal (P.g 1) • Measure.dirac 1
lemma g_le_one {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) : P.g t ≤ 1 := by
  rw [← P.g2]; exact P.mono ht ⟨by norm_num, by norm_num⟩ ht.2
lemma g1_le {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) : P.g 1 ≤ P.g t :=
  P.mono ⟨le_rfl, by norm_num⟩ ht ht.1
lemma g_nonneg {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) : 0 ≤ P.g t := le_trans P.g1 (P.g1_le ht)
lemma g1_le_one : P.g 1 ≤ 1 := P.g_le_one ⟨le_rfl, by norm_num⟩
instance isProb : IsProbabilityMeasure P.mu := by
  constructor
  unfold mu
  rw [Measure.add_apply, Measure.smul_apply, StieltjesFunction.measure_univ _ P.tendsto_bot P.tendsto_top]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [P.g1_le_one]) P.g1]
  simp
lemma mu_Iic {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) : P.mu (Iic s) = ENNReal.ofReal (P.g s) := by
  unfold mu
  rw [Measure.add_apply, Measure.smul_apply, StieltjesFunction.measure_Iic _ P.tendsto_bot]
  rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (show (1:ℝ) ∈ Iic s from hs.1)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [sf_apply]; unfold F; rw [clamp_of_mem hs]
  rw [← ENNReal.ofReal_add (by linarith [P.g1_le hs]) P.g1]; congr 1; ring
lemma mu_Iio {s : ℝ} (hs : s ∈ Ioc (1:ℝ) 2) : P.mu (Iio s) = ENNReal.ofReal (P.g s) := by
  unfold mu
  rw [Measure.add_apply, Measure.smul_apply, StieltjesFunction.measure_Iio _ P.tendsto_bot]
  rw [Measure.dirac_apply' _ measurableSet_Iio, indicator_of_mem (show (1:ℝ) ∈ Iio s from hs.1)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  have hl : Function.leftLim P.sf s = P.F s :=
    (P.F_cont.continuousAt.continuousWithinAt).leftLim_eq
  rw [hl]; unfold F; rw [clamp_of_mem (Ioc_subset_Icc_self hs)]
  have hs' : s ∈ Icc (1:ℝ) 2 := Ioc_subset_Icc_self hs
  rw [← ENNReal.ofReal_add (by linarith [P.g1_le hs']) P.g1]; congr 1; ring
lemma mu_Iio_one : P.mu (Iio 1) = 0 := by
  unfold mu
  rw [Measure.add_apply, Measure.smul_apply, StieltjesFunction.measure_Iio _ P.tendsto_bot]
  rw [Measure.dirac_apply' _ measurableSet_Iio, indicator_of_notMem (show (1:ℝ) ∉ Iio 1 by simp)]
  have hl : Function.leftLim P.sf 1 = P.F 1 :=
    (P.F_cont.continuousAt.continuousWithinAt).leftLim_eq
  rw [hl]; unfold F; rw [clamp_le_one le_rfl]; simp
lemma mu_Ioi_two : P.mu (Ioi 2) = 0 := by
  unfold mu
  rw [Measure.add_apply, Measure.smul_apply, StieltjesFunction.measure_Ioi _ P.tendsto_top]
  rw [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_notMem (show (1:ℝ) ∉ Ioi 2 by norm_num)]
  rw [sf_apply]; unfold F; rw [clamp_ge_two le_rfl, P.g2]; simp
lemma mu_compl : P.mu (Icc 1 2)ᶜ = 0 := by
  have : (Icc (1:ℝ) 2)ᶜ = Iio 1 ∪ Ioi 2 := by
    ext t; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  rw [this]
  exact measure_union_null P.mu_Iio_one P.mu_Ioi_two
lemma ae_mem : ∀ᵐ t ∂P.mu, t ∈ Icc (1:ℝ) 2 := by
  rw [ae_iff]; exact P.mu_compl
end Prof
lemma Prof.mu_congr (P : Prof) {A B : Set ℝ} (h : A ∩ Icc 1 2 = B ∩ Icc 1 2) : P.mu A = P.mu B := by
  rw [← measure_inter_conull (s := A) P.mu_compl, ← measure_inter_conull (s := B) P.mu_compl, h]
end TFAux
namespace TFAux
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable def PH : Prof where
  g t := t ^ 2 / 4
  cont := by fun_prop
  mono := by
    intro a ha b hb hab
    have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith [ha.1]) hab 2
    linarith
  g1 := by norm_num
  g2 := by norm_num
noncomputable def pk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
lemma pk_pos (k : ℕ) : 0 < pk k := by unfold pk; positivity
noncomputable def PL (k : ℕ) : Prof where
  g t := (cc / Dfun t) ^ pk k
  cont := by
    apply ContinuousOn.rpow_const
    · apply ContinuousOn.div continuousOn_const continuous_Dfun.continuousOn
      intro t ht; exact (Dfun_pos ht).ne'
    · intro t _; right; exact (pk_pos k).le
  mono := by
    intro a ha b hb hab
    apply Real.rpow_le_rpow (div_pos cc_pos (Dfun_pos ha)).le _ (pk_pos k).le
    apply div_le_div_of_nonneg_left cc_pos.le (Dfun_pos hb) (Dfun_antiOn ha.1 hab)
  g1 := Real.rpow_nonneg (div_pos cc_pos (Dfun_pos ⟨le_rfl, by norm_num⟩)).le _
  g2 := by
    show (cc / Dfun 2) ^ pk k = 1
    rw [Dfun_two, div_self cc_pos.ne', Real.one_rpow]
lemma PL_g (k : ℕ) (t : ℝ) : (PL k).g t = (cc / Dfun t) ^ pk k := rfl
lemma PH_g (t : ℝ) : PH.g t = t ^ 2 / 4 := rfl
lemma PL_g_pow {k : ℕ} {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) : (PL k).g t ^ (k + 1) = cc / Dfun t := by
  rw [PL_g, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos cc_pos (Dfun_pos ht)).le]
  unfold pk; push_cast
  rw [div_mul_cancel₀ _ (by positivity), Real.rpow_one]
lemma PH_PL {k : ℕ} {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    PH.g t * (PL k).g t ^ (k + 1) = Real.exp (2 * t - 4) := by
  rw [PL_g_pow ht, PH_g]; unfold cc Dfun
  have h1 : Real.exp (2 * t - 4) = Real.exp (-2) / Real.exp (2 - 2 * t) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hpos := Real.exp_pos (2 - 2 * t)
  have ht0 : t ≠ 0 := by linarith [ht.1]
  rw [h1]; field_simp
lemma Prof.mu_bfun_Iic (P : Prof) {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    P.mu (bfun ⁻¹' Iic (bfun s)) = ENNReal.ofReal (P.g s) := by
  rw [← P.mu_Iic hs]; apply P.mu_congr
  ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨(bfun_le_iff h1 hs.1).1 h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨(bfun_le_iff h1 hs.1).2 h, h1, h2⟩
lemma Prof.mu_bfun_Iio (P : Prof) {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    P.mu (bfun ⁻¹' Iio (bfun s)) = P.mu (Iio s) := by
  apply P.mu_congr
  ext t; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Icc]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨(bfun_lt_iff h1 hs.1).1 h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨(bfun_lt_iff h1 hs.1).2 h, h1, h2⟩
lemma Prof.mu_bfun_Iic_big (P : Prof) {a : ℝ} (ha : lam ≤ a) :
    P.mu (bfun ⁻¹' Iic a) = 1 := by
  rw [← measure_univ (μ := P.mu)]; apply P.mu_congr
  ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨le_trans (bfun_mem h).2 ha, h⟩
lemma exists_bfun {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ lam) : ∃ s ∈ Icc (1:ℝ) 2, bfun s = a := by
  have := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) continuous_bfun.continuousOn
  rw [bfun_one, bfun_two] at this
  exact this ⟨ha0, ha⟩
noncomputable def tinv (v : ℝ) : ℝ := sSup {t | t ∈ Icc (1:ℝ) 2 ∧ (t = 1 ∨ phiL t ≤ v)}
lemma tinv_set_bdd (v : ℝ) : BddAbove {t | t ∈ Icc (1:ℝ) 2 ∧ (t = 1 ∨ phiL t ≤ v)} :=
  ⟨2, fun t ht => ht.1.2⟩
lemma tinv_set_ne (v : ℝ) : ({t | t ∈ Icc (1:ℝ) 2 ∧ (t = 1 ∨ phiL t ≤ v)}).Nonempty :=
  ⟨1, ⟨le_rfl, by norm_num⟩, Or.inl rfl⟩
lemma tinv_mono : Monotone tinv := by
  intro v w hvw
  apply csSup_le_csSup (tinv_set_bdd w) (tinv_set_ne v)
  rintro t ⟨ht, h⟩
  exact ⟨ht, h.imp id (fun h => le_trans h hvw)⟩
lemma tinv_phiL {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) : tinv (phiL t) = t := by
  unfold tinv
  have : {s | s ∈ Icc (1:ℝ) 2 ∧ (s = 1 ∨ phiL s ≤ phiL t)} = Icc 1 t := by
    ext s; simp only [mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h | h⟩
      · exact ⟨h1, by rw [h]; exact ht.1⟩
      · exact ⟨h1, (phiL_le_iff h1 ht.1).1 h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 ht.2⟩, Or.inr ((phiL_le_iff h1 ht.1).2 h2)⟩
  rw [this, csSup_Icc ht.1]
lemma exists_phiL {v : ℝ} (hv : v ∈ Icc 0 (1 - 2 * Real.exp (-2))) :
    ∃ t ∈ Icc (1:ℝ) 2, phiL t = v := by
  have := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) continuous_phiL.continuousOn
  rw [phiL_one, phiL_two] at this
  exact this hv
noncomputable def stratL (v : ℝ) : ℝ := bfun (tinv v)
lemma measurable_stratL : Measurable stratL :=
  continuous_bfun.measurable.comp tinv_mono.measurable
noncomputable def phiH (k : ℕ) (t : ℝ) : ℝ := 1 - Dfun t / ((k : ℝ) + 2)
noncomputable def stratH (k : ℕ) (v : ℝ) : ℝ := 1 - ((k : ℝ) + 2) * (1 - v)
lemma measurable_stratH (k : ℕ) : Measurable (stratH k) := by unfold stratH; fun_prop
lemma measurable_phiH (k : ℕ) : Measurable (phiH k) := by
  unfold phiH; exact (measurable_const.sub (continuous_Dfun.measurable.div_const _))
lemma stratH_phiH (k : ℕ) (t : ℝ) : stratH k (phiH k t) = bfun t := by
  unfold stratH phiH bfun; field_simp; ring
noncomputable def typesF (k : ℕ) (i : Fin (k + 3)) : Set ℝ :=
  if i = 0 then Icc (1 - 1 / ((k : ℝ) + 2)) (1 - cc / ((k : ℝ) + 2))
  else Icc 0 (1 - 2 * Real.exp (-2))
noncomputable def lawF (k : ℕ) (i : Fin (k + 3)) : Measure ℝ :=
  if i = 0 then Measure.map (phiH k) PH.mu else Measure.map phiL (PL k).mu
lemma lawF_prob (k : ℕ) (i : Fin (k + 3)) : IsProbabilityMeasure (lawF k i) := by
  unfold lawF; split_ifs
  · exact Measure.isProbabilityMeasure_map (measurable_phiH k).aemeasurable
  · exact Measure.isProbabilityMeasure_map continuous_phiL.measurable.aemeasurable
lemma phiH_mem (k : ℕ) {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    phiH k t ∈ Icc (1 - 1 / ((k : ℝ) + 2)) (1 - cc / ((k : ℝ) + 2)) := by
  have h := Dfun_mem ht
  have hk : (0:ℝ) < (k : ℝ) + 2 := by positivity
  unfold phiH; constructor
  · have : Dfun t / ((k:ℝ) + 2) ≤ 1 / ((k:ℝ) + 2) := div_le_div_of_nonneg_right h.2 hk.le
    linarith
  · have : cc / ((k:ℝ) + 2) ≤ Dfun t / ((k:ℝ) + 2) := div_le_div_of_nonneg_right h.1 hk.le
    linarith
lemma lawF_conc (k : ℕ) (i : Fin (k + 3)) : lawF k i (typesF k i)ᶜ = 0 := by
  unfold lawF typesF; split_ifs
  · rw [Measure.map_apply (measurable_phiH k) (measurableSet_Icc.compl)]
    apply measure_mono_null _ PH.mu_compl
    intro t ht h; exact ht (phiH_mem k h)
  · rw [Measure.map_apply continuous_phiL.measurable (measurableSet_Icc.compl)]
    apply measure_mono_null _ (PL k).mu_compl
    intro t ht h; exact ht (phiL_mem h)
noncomputable def DF (k : ℕ) : ProcurementPoA.DeterministicCap.IndependentTypes (k + 2) where
  types := typesF k
  measurable_types i := by unfold typesF; split_ifs <;> exact measurableSet_Icc
  law := lawF k
  probability := lawF_prob k
  concentrated := lawF_conc k
noncomputable def stratF (k : ℕ) (i : Fin (k + 3)) : ℝ → ℝ :=
  if i = 0 then stratH k else stratL
lemma measurable_stratF (k : ℕ) (i : Fin (k + 3)) : Measurable (stratF k i) := by
  unfold stratF; split_ifs
  · exact measurable_stratH k
  · exact measurable_stratL
noncomputable def σF (k : ℕ) : ProcurementPoA.DeterministicCap.MixedProfile (k + 2) where
  bid i := Kernel.deterministic (stratF k i) (measurable_stratF k i)
  markov i := inferInstance
lemma exists_min_idx {m : ℕ} (x : Fin (m + 1) → ℝ) :
    (Finset.univ.filter (fun i => ∀ j, x i ≤ x j)).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  exact ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun j => hi j (Finset.mem_univ _)⟩
noncomputable def selF {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin (m + 1) :=
  (Finset.univ.filter (fun i => ∀ j, x i ≤ x j)).min' (exists_min_idx x)
lemma selF_spec {m : ℕ} (x : Fin (m + 1) → ℝ) : ∀ j, x (selF x) ≤ x j := by
  have := Finset.min'_mem _ (exists_min_idx x)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this
lemma selF_eq_iff {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    selF x = i ↔ (∀ j, x i ≤ x j) ∧ (∀ j, j < i → x i < x j) := by
  constructor
  · rintro rfl
    refine ⟨selF_spec x, fun j hj => ?_⟩
    by_contra h; push Not at h
    have hj' : j ∈ Finset.univ.filter (fun i => ∀ j, x i ≤ x j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro l; exact le_trans h (selF_spec x l)
    have := Finset.min'_le _ _ hj'
    exact absurd hj (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    have hi : i ∈ Finset.univ.filter (fun i => ∀ j, x i ≤ x j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
    apply le_antisymm (Finset.min'_le _ _ hi)
    by_contra h; push Not at h
    have := h2 _ h
    have h3 := selF_spec x i
    unfold selF at h3
    linarith
lemma measurable_selF {m : ℕ} : Measurable (selF (m := m)) := by
  apply measurable_to_countable'
  intro i
  have : selF ⁻¹' {i} = (⋂ j, {x : Fin (m + 1) → ℝ | x i ≤ x j}) ∩
      (⋂ j, {x : Fin (m + 1) → ℝ | j < i → x i < x j}) := by
    ext x; simp only [mem_preimage, mem_singleton_iff, selF_eq_iff, mem_inter_iff, mem_iInter,
      mem_setOf_eq]
  rw [this]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j < i
    · simp only [hj, true_implies]
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp only [hj, false_implies, setOf_true, MeasurableSet.univ]
noncomputable def τF (k : ℕ) : ProcurementPoA.DeterministicCap.TieRule (k + 2) where
  select := Kernel.deterministic selF measurable_selF
  markov := inferInstance
  lowest_only b := by
    rw [Kernel.deterministic_apply, ae_dirac_eq]
    exact Filter.eventually_pure.2 (selF_spec b)
end TFAux
namespace TFAux
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable def margH : Measure ℝ := Measure.map bfun PH.mu
noncomputable def margL (k : ℕ) : Measure ℝ := Measure.map bfun (PL k).mu
instance : IsProbabilityMeasure margH :=
  Measure.isProbabilityMeasure_map continuous_bfun.measurable.aemeasurable
instance (k : ℕ) : IsProbabilityMeasure (margL k) :=
  Measure.isProbabilityMeasure_map continuous_bfun.measurable.aemeasurable
noncomputable def νF (k : ℕ) (j : Fin (k + 3)) : Measure ℝ := if j = 0 then margH else margL k
instance (k : ℕ) (j : Fin (k + 3)) : IsProbabilityMeasure (νF k j) := by
  unfold νF; split_ifs <;> infer_instance
lemma marg_eq (k : ℕ) :
    ProcurementPoA.DeterministicCap.marginalBidLaw (DF k) (σF k) = νF k := by
  funext j
  unfold ProcurementPoA.DeterministicCap.marginalBidLaw
  show (Kernel.deterministic (stratF k j) (measurable_stratF k j)) ∘ₘ lawF k j = νF k j
  rw [Measure.deterministic_comp_eq_map]
  unfold lawF νF stratF margH margL
  split_ifs
  · rw [Measure.map_map (measurable_stratH k) (measurable_phiH k)]
    congr 1; funext t; exact stratH_phiH k t
  · rw [Measure.map_map measurable_stratL continuous_phiL.measurable]
    apply Measure.map_congr
    filter_upwards [(PL k).ae_mem] with t ht
    show bfun (tinv (phiL t)) = bfun t
    rw [tinv_phiL ht]
lemma win_eq (k : ℕ) (i : Fin (k + 3)) (b : ℝ) :
    FirstPrice.win (DF k) (τF k) (σF k) i b =
      ∫⁻ bs, (Measure.dirac (selF (fun j => -(Function.update bs i b j)))) {i}
        ∂(Measure.pi (νF k)) := by
  unfold FirstPrice.win
  rw [marg_eq k]
  simp only [τF, Kernel.deterministic_apply]
section generic
variable {m : ℕ} (ν : Fin (m + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
lemma dirac_sel_apply (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (Measure.dirac (selF x)) {i} = if selF x = i then 1 else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton i)]
  by_cases h : selF x = i
  · simp [h]
  · simp [h]
lemma win_le_prod (i : Fin (m + 1)) (b : ℝ) (S : Fin (m + 1) → Set ℝ)
    (hS : ∀ j, MeasurableSet (S j))
    (h : ∀ bs : Fin (m + 1) → ℝ, selF (fun j => -(Function.update bs i b j)) = i →
      ∀ j, j ≠ i → bs j ∈ S j) :
    ∫⁻ bs, (Measure.dirac (selF (fun j => -(Function.update bs i b j)))) {i} ∂(Measure.pi ν)
      ≤ ∏ j, ν j (if j = i then univ else S j) := by
  classical
  set T : Fin (m + 1) → Set ℝ := fun j => if j = i then univ else S j
  have hT : MeasurableSet (univ.pi T) := MeasurableSet.univ_pi fun j => by
    simp only [T]; split_ifs
    · exact MeasurableSet.univ
    · exact hS j
  calc _ ≤ ∫⁻ bs, (univ.pi T).indicator 1 bs ∂(Measure.pi ν) := by
        apply lintegral_mono; intro bs
        dsimp only
        rw [dirac_sel_apply]
        split_ifs with hs
        · rw [indicator_of_mem]; · simp
          intro j _; simp only [T]; split_ifs with hj
          · trivial
          · exact h bs hs j hj
        · exact bot_le
    _ = Measure.pi ν (univ.pi T) := lintegral_indicator_one hT
    _ = _ := Measure.pi_pi _ _
lemma win_ge_prod (i : Fin (m + 1)) (b : ℝ) (S : Fin (m + 1) → Set ℝ)
    (hS : ∀ j, MeasurableSet (S j))
    (h : ∀ bs : Fin (m + 1) → ℝ, (∀ j, j ≠ i → bs j ∈ S j) →
      selF (fun j => -(Function.update bs i b j)) = i) :
    ∏ j, ν j (if j = i then univ else S j) ≤
    ∫⁻ bs, (Measure.dirac (selF (fun j => -(Function.update bs i b j)))) {i} ∂(Measure.pi ν) := by
  classical
  set T : Fin (m + 1) → Set ℝ := fun j => if j = i then univ else S j
  have hT : MeasurableSet (univ.pi T) := MeasurableSet.univ_pi fun j => by
    simp only [T]; split_ifs
    · exact MeasurableSet.univ
    · exact hS j
  calc _ = Measure.pi ν (univ.pi T) := (Measure.pi_pi _ _).symm
    _ = ∫⁻ bs, (univ.pi T).indicator 1 bs ∂(Measure.pi ν) := (lintegral_indicator_one hT).symm
    _ ≤ _ := by
        apply lintegral_mono; intro bs
        by_cases hb : bs ∈ univ.pi T
        · have : selF (fun j => -(Function.update bs i b j)) = i := by
            apply h; intro j hj
            have := hb j (mem_univ j); simp only [T, hj, if_false] at this; exact this
          dsimp only
          rw [dirac_sel_apply, if_pos this, indicator_of_mem hb]; simp
        · rw [indicator_of_notMem hb]; exact bot_le
lemma win_le_one (i : Fin (m + 1)) (b : ℝ) :
    ∫⁻ bs, (Measure.dirac (selF (fun j => -(Function.update bs i b j)))) {i} ∂(Measure.pi ν) ≤ 1 := by
  calc _ ≤ ∫⁻ _, 1 ∂(Measure.pi ν) := lintegral_mono fun bs => prob_le_one
    _ = 1 := by simp
end generic
lemma update_self_eq {m : ℕ} (bs : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (b : ℝ) :
    Function.update bs i b i = b := Function.update_self _ _ _
lemma update_other_eq {m : ℕ} (bs : Fin (m + 1) → ℝ) {i j : Fin (m + 1)} (b : ℝ) (h : j ≠ i) :
    Function.update bs i b j = bs j := Function.update_of_ne h _ _
lemma winH_eq (k : ℕ) (b : ℝ) :
    FirstPrice.win (DF k) (τF k) (σF k) 0 b = (margL k (Iic b)) ^ (k + 2) := by
  rw [win_eq]
  apply le_antisymm
  · refine le_trans (win_le_prod (νF k) 0 b (fun _ => Iic b) (fun _ => measurableSet_Iic) ?_) ?_
    · intro bs hs j hj
      have := ((selF_eq_iff _ _).1 hs).1 j
      simp only [update_self_eq, update_other_eq bs b hj] at this
      simp only [mem_Iic]; linarith
    · rw [Fin.prod_univ_succ]; simp [νF, Fin.succ_ne_zero]
  · refine le_trans (le_of_eq ?_) (win_ge_prod (νF k) 0 b (fun _ => Iic b) (fun _ => measurableSet_Iic) ?_)
    · rw [Fin.prod_univ_succ]; simp [νF, Fin.succ_ne_zero]
    · intro bs hb
      rw [selF_eq_iff]
      refine ⟨fun j => ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
      by_cases hj : j = 0
      · rw [hj]
      · have := hb j hj
        simp only [mem_Iic] at this
        simp only [update_self_eq, update_other_eq bs b hj]; linarith
lemma prod_ite_one {m : ℕ} (i' : Fin m) (c : ℝ≥0∞) :
    ∏ j : Fin m, (if j = i' then 1 else c) = c ^ (m - 1) := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_ne' Finset.univ i', Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
lemma prod_meas_ite {m : ℕ} (i' : Fin m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Set ℝ) :
    ∏ j : Fin m, μ (if j = i' then univ else S) = μ S ^ (m - 1) := by
  rw [← prod_ite_one i' (μ S)]
  congr 1; funext j; split_ifs <;> simp
lemma winL_le (k : ℕ) (i' : Fin (k + 2)) (b : ℝ) :
    FirstPrice.win (DF k) (τF k) (σF k) i'.succ b ≤ margH (Iio b) * (margL k (Iic b)) ^ (k + 1) := by
  rw [win_eq]
  refine le_trans (win_le_prod (νF k) i'.succ b (fun j => if j = 0 then Iio b else Iic b)
    (fun j => by split_ifs <;> first | exact measurableSet_Iio | exact measurableSet_Iic) ?_) ?_
  · intro bs hs j hj
    obtain ⟨h1, h2⟩ := (selF_eq_iff _ _).1 hs
    by_cases hj0 : j = 0
    · subst hj0
      have := h2 0 (Fin.succ_pos i')
      simp only [update_self_eq, update_other_eq bs b hj] at this
      show bs 0 ∈ (if (0 : Fin (k + 3)) = 0 then Iio b else Iic b)
      rw [if_pos rfl]; simp only [mem_Iio]; linarith
    · have := h1 j
      simp only [update_self_eq, update_other_eq bs b hj] at this
      simp only [hj0, if_false, mem_Iic]; linarith
  · rw [Fin.prod_univ_succ]
    simp only [νF, (Fin.succ_ne_zero i').symm, if_false, Fin.succ_ne_zero, Fin.succ_inj, ite_true]
    rw [prod_meas_ite]; simp
lemma winL_ge (k : ℕ) (i' : Fin (k + 2)) (b : ℝ) :
    margH (Iio b) * (margL k (Iio b)) ^ (k + 1) ≤ FirstPrice.win (DF k) (τF k) (σF k) i'.succ b := by
  rw [win_eq]
  refine le_trans (le_of_eq ?_) (win_ge_prod (νF k) i'.succ b (fun _ => Iio b)
    (fun _ => measurableSet_Iio) ?_)
  · rw [Fin.prod_univ_succ]
    simp only [νF, (Fin.succ_ne_zero i').symm, if_false, Fin.succ_ne_zero, Fin.succ_inj, ite_true]
    rw [prod_meas_ite]; simp
  · intro bs hb
    rw [selF_eq_iff]
    have key : ∀ j, j ≠ i'.succ → (fun j => -(Function.update bs i'.succ b j)) i'.succ <
        (fun j => -(Function.update bs i'.succ b j)) j := by
      intro j hj
      have := hb j hj; simp only [mem_Iio] at this
      simp only [update_self_eq, update_other_eq bs b hj]; linarith
    refine ⟨fun j => ?_, fun j hj => key j (ne_of_lt hj)⟩
    by_cases hj : j = i'.succ
    · rw [hj]
    · exact (key j hj).le
lemma margL_Iic_bfun (k : ℕ) {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    margL k (Iic (bfun s)) = ENNReal.ofReal ((PL k).g s) := by
  unfold margL; rw [Measure.map_apply continuous_bfun.measurable measurableSet_Iic]
  exact (PL k).mu_bfun_Iic hs
lemma margL_Iio_bfun (k : ℕ) {s : ℝ} (hs : s ∈ Ioc (1:ℝ) 2) :
    margL k (Iio (bfun s)) = ENNReal.ofReal ((PL k).g s) := by
  unfold margL; rw [Measure.map_apply continuous_bfun.measurable measurableSet_Iio]
  rw [(PL k).mu_bfun_Iio (Ioc_subset_Icc_self hs)]; exact (PL k).mu_Iio hs
lemma margL_Iic_big (k : ℕ) {a : ℝ} (ha : lam ≤ a) : margL k (Iic a) = 1 := by
  unfold margL; rw [Measure.map_apply continuous_bfun.measurable measurableSet_Iic]
  exact (PL k).mu_bfun_Iic_big ha
lemma margH_Iio_bfun_le {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    margH (Iio (bfun s)) ≤ ENNReal.ofReal (PH.g s) := by
  unfold margH; rw [Measure.map_apply continuous_bfun.measurable measurableSet_Iio]
  rw [PH.mu_bfun_Iio hs, ← PH.mu_Iic hs]
  exact measure_mono Iio_subset_Iic_self
lemma margH_Iio_bfun (s : ℝ) (hs : s ∈ Ioc (1:ℝ) 2) :
    margH (Iio (bfun s)) = ENNReal.ofReal (PH.g s) := by
  unfold margH; rw [Measure.map_apply continuous_bfun.measurable measurableSet_Iio]
  rw [PH.mu_bfun_Iio (Ioc_subset_Icc_self hs)]; exact PH.mu_Iio hs
lemma winL_le_exp (k : ℕ) (i' : Fin (k + 2)) {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    (FirstPrice.win (DF k) (τF k) (σF k) i'.succ (bfun s)).toReal ≤ Real.exp (2 * s - 4) := by
  have h := winL_le k i' (bfun s)
  rw [margL_Iic_bfun k hs] at h
  have h2 : margH (Iio (bfun s)) * ENNReal.ofReal ((PL k).g s) ^ (k + 1)
      ≤ ENNReal.ofReal (Real.exp (2 * s - 4)) := by
    rw [← PH_PL (k := k) hs, ENNReal.ofReal_mul (PH.g_nonneg hs),
      ENNReal.ofReal_pow ((PL k).g_nonneg hs)]
    exact mul_le_mul_left (margH_Iio_bfun_le hs) _
  have := le_trans h h2
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le this
lemma winL_ge_exp (k : ℕ) (i' : Fin (k + 2)) {s : ℝ} (hs : s ∈ Ioc (1:ℝ) 2) :
    Real.exp (2 * s - 4) ≤ (FirstPrice.win (DF k) (τF k) (σF k) i'.succ (bfun s)).toReal := by
  have h := winL_ge k i' (bfun s)
  rw [margL_Iio_bfun k hs, margH_Iio_bfun s hs] at h
  have hs' := Ioc_subset_Icc_self hs
  rw [← ENNReal.ofReal_pow ((PL k).g_nonneg hs'), ← ENNReal.ofReal_mul (PH.g_nonneg hs'),
    PH_PL hs'] at h
  have hfin : FirstPrice.win (DF k) (τF k) (σF k) i'.succ (bfun s) ≠ ⊤ := by
    rw [win_eq]; exact ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one _ _ _)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h
lemma win_toReal_le_one (k : ℕ) (i : Fin (k + 3)) (b : ℝ) :
    (FirstPrice.win (DF k) (τF k) (σF k) i b).toReal ≤ 1 := by
  rw [win_eq]
  have := win_le_one (νF k) i b
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
end TFAux
namespace TFAux
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
lemma winH_val (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ lam) :
    (FirstPrice.win (DF k) (τF k) (σF k) 0 a).toReal
      = (cc / (1 - a)) ^ (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  obtain ⟨s, hs, rfl⟩ := exists_bfun ha0 ha
  rw [winH_eq, margL_Iic_bfun k hs, ENNReal.toReal_pow, ENNReal.toReal_ofReal ((PL k).g_nonneg hs),
    PL_g]
  have h1 : 1 - bfun s = Dfun s := by unfold bfun; ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos cc_pos (Dfun_pos hs)).le]
  congr 1; unfold pk; push_cast; field_simp
lemma winH_big (k : ℕ) {a : ℝ} (ha : lam ≤ a) :
    (FirstPrice.win (DF k) (τF k) (σF k) 0 a).toReal = 1 := by
  rw [winH_eq, margL_Iic_big k ha]; simp
lemma lam_pos : 0 < lam := by unfold lam; linarith [cc_lt_one]
lemma bne_H (k : ℕ) {v : ℝ}
    (hv : v ∈ Icc (1 - 1 / ((k : ℝ) + 2)) (1 - cc / ((k : ℝ) + 2))) :
    0 ≤ stratH k v ∧ stratH k v ≤ v ∧ ∀ a : ℝ, 0 ≤ a →
      FirstPrice.utility (DF k) (τF k) (σF k) 0 v a ≤
        FirstPrice.utility (DF k) (τF k) (σF k) 0 v (stratH k v) := by
  set n : ℝ := (k : ℝ) + 2 with hn
  have hn2 : (2:ℝ) ≤ n := by rw [hn]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hnpos : 0 < n := by linarith
  set y : ℝ := n * (1 - v) with hy
  have hy1 : y ≤ 1 := by
    have := hv.1
    have h' : 1 - v ≤ 1 / n := by linarith
    rw [hy]; calc n * (1 - v) ≤ n * (1 / n) := mul_le_mul_of_nonneg_left h' hnpos.le
      _ = 1 := by field_simp
  have hycc : cc ≤ y := by
    have := hv.2
    have h' : cc / n ≤ 1 - v := by linarith
    rw [hy]; calc cc = n * (cc / n) := by field_simp
      _ ≤ n * (1 - v) := mul_le_mul_of_nonneg_left h' hnpos.le
  have hypos : 0 < y := lt_of_lt_of_le cc_pos hycc
  have hb0 : stratH k v = 1 - y := by unfold stratH; rw [hy, hn]
  have hv' : v = 1 - y / n := by rw [hy]; field_simp; ring
  have hm : ((k : ℝ) + 2) / ((k : ℝ) + 1) = n / (n - 1) := by rw [hn]; ring_nf
  have hb0lam : 1 - y ≤ lam := by unfold lam; linarith
  have hb0nn : 0 ≤ 1 - y := by linarith
  have hR : FirstPrice.utility (DF k) (τF k) (σF k) 0 v (stratH k v)
      = (y - y / n) * (cc / y) ^ (n / (n - 1)) := by
    unfold FirstPrice.utility
    rw [hb0, winH_val k hb0nn hb0lam, hm]
    congr 1
    · rw [hv']; ring
    · congr 1; ring_nf
  refine ⟨by rw [hb0]; exact hb0nn, by rw [hb0, hv']; have : y / n ≤ y := div_le_self hypos.le (by linarith); linarith, ?_⟩
  have hsmall : ∀ a : ℝ, 0 ≤ a → a ≤ lam →
      FirstPrice.utility (DF k) (τF k) (σF k) 0 v a ≤ (y - y / n) * (cc / y) ^ (n / (n - 1)) := by
    intro a ha0 ha
    unfold FirstPrice.utility
    rw [winH_val k ha0 ha, hm]
    have hx : 0 < 1 - a := by have := lam_pos; unfold lam at ha; linarith [cc_pos]
    have := high_ineq (x := 1 - a) (y := y) (C := cc) (m := n / (n - 1)) (n := n) hx hypos cc_pos
      (by linarith) rfl
    have hva : v - a = (1 - a) - y / n := by rw [hv']; ring
    rw [hva]; exact this
  intro a ha0
  rw [hR]
  by_cases ha : a ≤ lam
  · exact hsmall a ha0 ha
  · push Not at ha
    have h1 := hsmall lam lam_pos.le le_rfl
    unfold FirstPrice.utility at h1 ⊢
    rw [winH_big k ha.le]
    rw [winH_big k le_rfl] at h1
    linarith
lemma tinv_spec {v : ℝ} (hv : v ∈ Icc 0 (1 - 2 * Real.exp (-2))) :
    tinv v ∈ Icc (1:ℝ) 2 ∧ phiL (tinv v) = v := by
  obtain ⟨t, ht, rfl⟩ := exists_phiL hv
  rw [tinv_phiL ht]; exact ⟨ht, rfl⟩
lemma utility_nonneg_L (k : ℕ) (i' : Fin (k + 2)) {v b : ℝ} (hvb : b ≤ v) :
    0 ≤ FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v b := by
  unfold FirstPrice.utility
  exact mul_nonneg (by linarith) ENNReal.toReal_nonneg
lemma bne_L (k : ℕ) (i' : Fin (k + 2)) {v : ℝ} (hv : v ∈ Icc 0 (1 - 2 * Real.exp (-2))) :
    0 ≤ stratL v ∧ stratL v ≤ v ∧ ∀ a : ℝ, 0 ≤ a →
      FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v a ≤
        FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v (stratL v) := by
  obtain ⟨ht0, hphi⟩ := tinv_spec hv
  set t0 := tinv v
  have hb0 : stratL v = bfun t0 := rfl
  have hb0v : bfun t0 ≤ v := by rw [← hphi]; exact bfun_le_phiL ht0.1
  have hR0 : 0 ≤ FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v (stratL v) :=
    utility_nonneg_L k i' (by rw [hb0]; exact hb0v)
  have hbase : (phiL t0 - bfun t0) * Real.exp (2 * t0 - 4) ≤
      FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v (stratL v) := by
    rcases eq_or_lt_of_le ht0.1 with h | h
    · rw [← h, phiL_one, bfun_one]; simpa using hR0
    · unfold FirstPrice.utility
      rw [hb0, hphi]
      exact mul_le_mul_of_nonneg_left (winL_ge_exp k i' ⟨h, ht0.2⟩) (by linarith)
  refine ⟨by rw [hb0]; exact (bfun_mem ht0).1, by rw [hb0]; exact hb0v, ?_⟩
  intro a ha0
  by_cases hva : v ≤ a
  · have : FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v a ≤ 0 := by
      unfold FirstPrice.utility
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg
    linarith
  push Not at hva
  by_cases ha : a ≤ lam
  · obtain ⟨s, hs, rfl⟩ := exists_bfun ha0 ha
    have h1 : FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v (bfun s) ≤
        (phiL t0 - bfun s) * Real.exp (2 * s - 4) := by
      unfold FirstPrice.utility
      rw [hphi]
      exact mul_le_mul_of_nonneg_left (winL_le_exp k i' hs) (by linarith)
    exact le_trans h1 (le_trans (low_ineq hs ht0) hbase)
  · push Not at ha
    have h1 : FirstPrice.utility (DF k) (τF k) (σF k) i'.succ v a ≤ v - a := by
      unfold FirstPrice.utility
      have := win_toReal_le_one k i'.succ a
      have h0 : 0 ≤ (FirstPrice.win (DF k) (τF k) (σF k) i'.succ a).toReal := ENNReal.toReal_nonneg
      nlinarith
    have h2 := low_ineq (s := 2) ⟨by norm_num, le_rfl⟩ ht0
    rw [bfun_two, show (2:ℝ) * 2 - 4 = 0 by norm_num, Real.exp_zero, mul_one, hphi] at h2
    rw [hphi] at hbase
    linarith
lemma isBNE (k : ℕ) : FirstPrice.IsBNE (DF k) (τF k) (σF k) := by
  intro i v hv
  show ∀ᵐ b ∂(Kernel.deterministic (stratF k i) (measurable_stratF k i) v), _
  rw [Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]
  induction i using Fin.cases with
  | zero =>
    have hv' : v ∈ Icc (1 - 1 / ((k : ℝ) + 2)) (1 - cc / ((k : ℝ) + 2)) := by
      have : (DF k).types 0 = typesF k 0 := rfl
      rw [this] at hv; unfold typesF at hv; simpa using hv
    have : stratF k 0 v = stratH k v := by unfold stratF; simp
    rw [this]; exact bne_H k hv'
  | succ i' =>
    have hv' : v ∈ Icc 0 (1 - 2 * Real.exp (-2)) := by
      have : (DF k).types i'.succ = typesF k i'.succ := rfl
      rw [this] at hv; unfold typesF at hv; simpa [Fin.succ_ne_zero] using hv
    have : stratF k i'.succ v = stratL v := by unfold stratF; simp [Fin.succ_ne_zero]
    rw [this]; exact bne_L k i' hv'
end TFAux
namespace TFAux
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
section marg
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [MeasurableSpace α]
omit [Fintype ι] in
lemma measurable_upd_left (i : ι) (a : α) : Measurable (fun x : ι → α => Function.update x i a) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  simp only [Function.update_apply]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply j
omit [Fintype ι] in
lemma measurable_upd (i : ι) : Measurable (fun p : α × (ι → α) => Function.update p.2 i p.1) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  simp only [Function.update_apply]
  split_ifs
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd
lemma pi_update_eq (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    Measure.map (fun p : α × (ι → α) => Function.update p.2 i p.1) ((μ i).prod (Measure.pi μ))
      = Measure.pi μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_upd i) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : α × (ι → α) => Function.update p.2 i p.1) ⁻¹' (univ.pi s)
      = s i ×ˢ univ.pi (fun j => if j = i then univ else s j) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj]
      · have := h j; rw [Function.update_of_ne hj] at this; simp [hj, this]
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · have := h2 j; rw [Function.update_of_ne hj]; simpa [hj] using this
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fintype.prod_eq_mul_prod_compl i,
    Fintype.prod_eq_mul_prod_compl i (fun j => μ j (s j))]
  simp only [if_true, measure_univ, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have : j ≠ i := by simpa using hj
  simp [this]
lemma lintegral_pi_marg (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    (F : (ι → α) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂Measure.pi μ = ∫⁻ a, ∫⁻ x, F (Function.update x i a) ∂Measure.pi μ ∂μ i := by
  conv_lhs => rw [← pi_update_eq μ i]
  rw [lintegral_map hF (measurable_upd i)]
  exact lintegral_prod (fun p : α × (ι → α) => F (Function.update p.2 i p.1))
    (hF.comp (measurable_upd i)).aemeasurable
end marg
section generic
open ProcurementPoA.DeterministicCap
variable {n : ℕ} (D : IndependentTypes n) (τ : TieRule n) (σ : MixedProfile n)
lemma measurable_selcoord (i : Suppliers n) :
    Measurable (fun x : Suppliers n → ℝ × ℝ => τ.select (fun j => -(x j).2) {i}) :=
  (τ.select.measurable_coe (measurableSet_singleton i)).comp
    (measurable_pi_lambda _ (fun j => ((measurable_pi_apply j).snd).neg))
lemma pi_marginal_eq :
    Measure.map (fun x : Suppliers n → ℝ × ℝ => fun j => (x j).2) (playLaw D σ)
      = Measure.pi (marginalBidLaw D σ) := by
  unfold playLaw
  rw [Measure.pi_map_pi (fun j => measurable_snd.aemeasurable)]
  congr 1; funext j
  unfold marginalBidLaw
  rw [← Measure.snd_compProd]; rfl
lemma loss_marg (i : Suppliers n) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (x i).1 * τ.select (fun j => -(x j).2) {i} ∂playLaw D σ
      = ∫⁻ p, f p.1 * FirstPrice.win D τ σ i p.2 ∂(D.law i ⊗ₘ σ.bid i) := by
  have hF : Measurable (fun x : Suppliers n → ℝ × ℝ => f (x i).1 * τ.select (fun j => -(x j).2) {i}) :=
    (hf.comp (measurable_pi_apply i).fst).mul (measurable_selcoord τ i)
  unfold playLaw
  rw [lintegral_pi_marg _ i _ hF]
  apply lintegral_congr; intro p
  simp only [Function.update_self]
  have hm1 : Measurable (fun x : Suppliers n → ℝ × ℝ =>
      τ.select (fun j => -(Function.update x i p j).2) {i}) :=
    (measurable_selcoord τ i).comp (measurable_upd_left i p)
  rw [lintegral_const_mul _ hm1]
  congr 1
  unfold FirstPrice.win
  rw [← pi_marginal_eq D σ]
  unfold playLaw
  have hm : Measurable (fun bs : Suppliers n → ℝ => τ.select (fun j => -(Function.update bs i p.2 j)) {i}) :=
    (τ.select.measurable_coe (measurableSet_singleton i)).comp
      (measurable_pi_lambda _ (fun j => ((measurable_pi_apply j).comp
        (measurable_upd_left i p.2)).neg))
  rw [lintegral_map hm (measurable_pi_lambda _ (fun j => (measurable_pi_apply j).snd))]
  apply lintegral_congr; intro x
  congr 2; funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]
lemma sel_total :
    ∑ i, ∫⁻ x, τ.select (fun j => -(x j).2) {i} ∂playLaw D σ = 1 := by
  rw [← lintegral_finsetSum _ (fun i _ => measurable_selcoord τ i)]
  have hsum : ∀ x : Suppliers n → ℝ × ℝ, ∑ i, τ.select (fun j => -(x j).2) {i} = 1 := by
    intro x
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have : IsProbabilityMeasure (playLaw D σ) := by unfold playLaw; infer_instance
  simp only [hsum, lintegral_const, measure_univ, mul_one]
lemma play_ae_type (i : Suppliers n) : ∀ᵐ x ∂playLaw D σ, (x i).1 ∈ D.types i := by
  rw [ae_iff]
  have hpre : {x : Suppliers n → ℝ × ℝ | ¬ (x i).1 ∈ D.types i}
      = (fun x : Suppliers n → ℝ × ℝ => (x i).1) ⁻¹' (D.types i)ᶜ := rfl
  rw [hpre, ← Measure.map_apply ((measurable_pi_apply i).fst) (D.measurable_types i).compl]
  have : Measure.map (fun x : Suppliers n → ℝ × ℝ => (x i).1) (playLaw D σ) = D.law i := by
    have h1 : (fun x : Suppliers n → ℝ × ℝ => (x i).1) = Prod.fst ∘ Function.eval i := rfl
    rw [h1, ← Measure.map_map measurable_fst (measurable_pi_apply i)]
    unfold playLaw
    rw [(measurePreserving_eval (fun j => D.law j ⊗ₘ σ.bid j) i).map_eq]
    exact Measure.fst_compProd _ _
  rw [this]; exact D.concentrated i
lemma welfare_eq (hT : ∀ i, D.types i ⊆ Icc 0 1) :
    (FirstPrice.welfare D τ σ).toReal = 1 - ∑ i, (∫⁻ x, ENNReal.ofReal (1 - (x i).1) *
        τ.select (fun j => -(x j).2) {i} ∂playLaw D σ).toReal := by
  set S : Suppliers n → (Suppliers n → ℝ × ℝ) → ℝ≥0∞ := fun i x => τ.select (fun j => -(x j).2) {i}
  set W : Suppliers n → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (x i).1 * S i x ∂playLaw D σ
  set L : Suppliers n → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (1 - (x i).1) * S i x ∂playLaw D σ
  set P : Suppliers n → ℝ≥0∞ := fun i => ∫⁻ x, S i x ∂playLaw D σ
  have hS : ∀ i, Measurable (S i) := fun i => measurable_selcoord τ i
  have hwel : FirstPrice.welfare D τ σ = ∑ i, W i := by
    unfold FirstPrice.welfare
    exact lintegral_finsetSum (s := Finset.univ) (f := fun i x => ENNReal.ofReal (x i).1 * S i x)
      (fun i _ => (ENNReal.measurable_ofReal.comp (measurable_pi_apply i).fst).mul (hS i))
  have hWL : ∀ i, W i + L i = P i := by
    intro i
    simp only [W, L, P]
    rw [← lintegral_add_left (f := fun x => ENNReal.ofReal (x i).1 * S i x)
      ((ENNReal.measurable_ofReal.comp (measurable_pi_apply i).fst).mul (hS i))]
    apply lintegral_congr_ae
    filter_upwards [play_ae_type D σ i] with x hx
    have hx' := hT i hx
    rw [← add_mul, ← ENNReal.ofReal_add hx'.1 (by linarith [hx'.2])]
    simp
  have hP1 : ∑ i, P i = 1 := sel_total D τ σ
  have hPle : ∀ i, P i ≤ 1 := fun i => by
    rw [← hP1]; exact Finset.single_le_sum (f := P) (fun _ _ => bot_le) (Finset.mem_univ i)
  have hPfin : ∀ i, P i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hPle i)
  have hWfin : ∀ i, W i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hPfin i) (by rw [← hWL i]; exact le_self_add)
  have hLfin : ∀ i, L i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hPfin i) (by rw [← hWL i]; exact le_add_self)
  have hreal : ∀ i, (W i).toReal = (P i).toReal - (L i).toReal := by
    intro i; rw [← hWL i, ENNReal.toReal_add (hWfin i) (hLfin i)]; ring
  have hP1r : ∑ i, (P i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => hPfin i), hP1]; simp
  rw [hwel, ENNReal.toReal_sum (fun i _ => hWfin i)]
  simp only [hreal, Finset.sum_sub_distrib, hP1r]
  rfl
end generic
end TFAux
namespace TFAux
open MeasureTheory Filter Topology Set intervalIntegral
noncomputable def Lf (r : ℝ) : ℝ := Real.log (Dfun r) - Real.log cc
lemma log_cc : Real.log cc = 2 * Real.log 2 - 2 := by
  unfold cc
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
lemma log_Dfun {r : ℝ} (hr : 0 < r) : Real.log (Dfun r) = 2 * Real.log r + (2 - 2 * r) := by
  unfold Dfun
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]; push_cast; ring
lemma Lf_eq {r : ℝ} (hr : 0 < r) : Lf r = 2 * Real.log r + (2 - 2 * r) - (2 * Real.log 2 - 2) := by
  unfold Lf; rw [log_Dfun hr, log_cc]
lemma Lf_nonneg {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) : 0 ≤ Lf r := by
  unfold Lf
  have := Real.log_le_log cc_pos (Dfun_mem hr).1
  linarith
lemma Lf_le_one {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) : Lf r ≤ 1 := by
  unfold Lf
  have h1 : Real.log (Dfun r) ≤ 0 := Real.log_nonpos (Dfun_pos hr).le (Dfun_mem hr).2
  rw [log_cc]
  have := Real.log_two_gt_d9
  linarith
lemma Lf_one : Lf 1 = 2 - 2 * Real.log 2 := by
  rw [Lf_eq (by norm_num)]; simp
lemma continuousOn_Lf : ContinuousOn Lf (Icc 1 2) := by
  unfold Lf
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.log continuous_Dfun.continuousOn
  intro r hr; exact (Dfun_pos hr).ne'
lemma integral_Lf : ∫ r in (1:ℝ)..2, Lf r = 4 * Real.log 2 - 3 - (2 * Real.log 2 - 2) := by
  have h : ∫ r in (1:ℝ)..2, Lf r
      = ∫ r in (1:ℝ)..2, (2 * Real.log r + (2 - 2 * r) - (2 * Real.log 2 - 2)) := by
    apply integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num)] at hr
    exact Lf_eq (by linarith [hr.1])
  rw [h]
  have i1 : IntervalIntegrable (fun r : ℝ => 2 * Real.log r) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro r hr; rw [uIcc_of_le (by norm_num)] at hr; simp; linarith [hr.1]
  have i2 : IntervalIntegrable (fun r : ℝ => 2 - 2 * r) volume 1 2 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [integral_sub (i1.add i2) intervalIntegrable_const, integral_add i1 i2,
    intervalIntegral.integral_const_mul, integral_log, integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp; ring
lemma Lf_total : Lf 1 + ∫ r in (1:ℝ)..2, Lf r = 1 := by
  rw [Lf_one, integral_Lf]; ring
lemma PL_g_exp (k : ℕ) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
    (PL k).g r = Real.exp (-(pk k * Lf r)) := by
  rw [PL_g, Real.rpow_def_of_pos (div_pos cc_pos (Dfun_pos hr))]
  congr 1
  unfold Lf; rw [Real.log_div cc_pos.ne' (Dfun_pos hr).ne']; ring
lemma pk_le_one (k : ℕ) : pk k ≤ 1 := by
  unfold pk; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
lemma g_upper (k : ℕ) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) : 1 - (PL k).g r ≤ pk k * Lf r := by
  rw [PL_g_exp k hr]
  have := Real.add_one_le_exp (-(pk k * Lf r))
  linarith
lemma g_lower (k : ℕ) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
    pk k * Lf r - pk k ^ 2 ≤ 1 - (PL k).g r := by
  rw [PL_g_exp k hr]
  set x := pk k * Lf r
  have hx0 : 0 ≤ x := mul_nonneg (pk_pos k).le (Lf_nonneg hr)
  have hxp : x ≤ pk k := by
    have := mul_le_mul_of_nonneg_left (Lf_le_one hr) (pk_pos k).le
    simpa [x] using this
  have hx1 : x ≤ 1 := le_trans hxp (pk_le_one k)
  have habs := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
  have h2 := (abs_le.1 habs).2
  have h3 : x ^ 2 ≤ pk k ^ 2 := pow_le_pow_left₀ hx0 hxp 2
  have : (-x) ^ 2 = x ^ 2 := by ring
  linarith
noncomputable def Ek (k : ℕ) : ℝ := (1 - (PL k).g 1) + ∫ r in (1:ℝ)..2, (1 - (PL k).g r)
lemma Ek_bounds (k : ℕ) : pk k - 2 * pk k ^ 2 ≤ Ek k ∧ Ek k ≤ pk k := by
  have hmem1 : (1:ℝ) ∈ Icc (1:ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hI : uIcc (1:ℝ) 2 = Icc 1 2 := uIcc_of_le (by norm_num)
  have iG : IntervalIntegrable (fun r => 1 - (PL k).g r) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable; rw [hI]
    exact continuousOn_const.sub (PL k).cont
  have iL : IntervalIntegrable (fun r => pk k * Lf r) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable; rw [hI]
    exact continuousOn_const.mul continuousOn_Lf
  have iL' : IntervalIntegrable Lf volume 1 2 := by
    apply ContinuousOn.intervalIntegrable; rw [hI]; exact continuousOn_Lf
  have iLm : IntervalIntegrable (fun r => pk k * Lf r - pk k ^ 2) volume 1 2 :=
    iL.sub intervalIntegrable_const
  have hup := integral_mono_on (by norm_num) iG iL (fun r hr => g_upper k hr)
  have hlo := integral_mono_on (by norm_num) iLm iG (fun r hr => g_lower k hr)
  rw [intervalIntegral.integral_const_mul] at hup
  rw [integral_sub iL intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hlo
  have h1u := g_upper k hmem1
  have h1l := g_lower k hmem1
  have htot := Lf_total
  have hp := (pk_pos k).le
  unfold Ek
  simp only [smul_eq_mul] at hlo
  constructor
  · nlinarith
  · nlinarith
lemma pk_tendsto : Tendsto pk atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have e : pk = fun n : ℕ => 1 / ((n : ℝ) + 1) := rfl
  rw [e]; exact this
lemma Ek_tendsto : Tendsto (fun k : ℕ => ((k : ℝ) + 2) * Ek k) atTop (𝓝 1) := by
  have hk : ∀ k : ℕ, ((k : ℝ) + 2) * pk k = 1 + pk k := by
    intro k; unfold pk; field_simp; ring
  have hlo : Tendsto (fun k : ℕ => (1 + pk k) - 2 * (pk k + pk k ^ 2)) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).add pk_tendsto).sub
      ((pk_tendsto.add (pk_tendsto.pow 2)).const_mul (2:ℝ))
    simpa using this
  have hhi : Tendsto (fun k : ℕ => 1 + pk k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add pk_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro k
    have h := (Ek_bounds k).1
    have hpos : (0:ℝ) ≤ (k : ℝ) + 2 := by positivity
    have := mul_le_mul_of_nonneg_left h hpos
    have e : ((k : ℝ) + 2) * (pk k - 2 * pk k ^ 2) = (1 + pk k) - 2 * (pk k + pk k ^ 2) := by
      have := hk k
      nlinarith [this]
    simp only; linarith
  · intro k
    have h := (Ek_bounds k).2
    have hpos : (0:ℝ) ≤ (k : ℝ) + 2 := by positivity
    have := mul_le_mul_of_nonneg_left h hpos
    simp only; rw [← hk k]; exact this
end TFAux
namespace TFAux
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
lemma Prof.mu_Ioc (P : Prof) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
    P.mu (Ioc r 2) = ENNReal.ofReal (1 - P.g r) := by
  have hU : Iic r ∪ Ioc r 2 = Iic 2 := Iic_union_Ioc_eq_Iic hr.2
  have hD : Disjoint (Iic r) (Ioc r 2) := by
    rw [Set.disjoint_left]; intro x h1 h2; exact absurd h1 (not_le.2 h2.1)
  have h := measure_union hD measurableSet_Ioc (μ := P.mu)
  rw [hU, P.mu_Iic ⟨by norm_num, le_rfl⟩, P.g2, P.mu_Iic hr, ENNReal.ofReal_one] at h
  rw [ENNReal.ofReal_sub _ (P.g_nonneg hr), ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact h.symm)
lemma Prof.layer (P : Prof) :
    ∫⁻ t in Ioc (1:ℝ) 2, ENNReal.ofReal t ∂P.mu
      = ENNReal.ofReal ((1 - P.g 1) + ∫ r in (1:ℝ)..2, (1 - P.g r)) := by
  set A : Set ℝ := Ioc 1 2
  have hA : MeasurableSet A := measurableSet_Ioc
  have h1 : ∀ t ∈ A, ENNReal.ofReal t = 1 + ∫⁻ r in A, (Iio t).indicator 1 r := by
    intro t ht
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      mul_one]
    have : Iio t ∩ A = Ioo 1 t := by
      ext x; simp only [A, mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [ht.2]⟩
    rw [this, Real.volume_Ioo, one_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (by linarith [ht.1])]
    congr 1; ring
  rw [setLIntegral_congr_fun hA (fun t ht => h1 t ht)]
  have hmeas : Measurable (fun p : ℝ × ℝ => (Iio p.1).indicator (1 : ℝ → ℝ≥0∞) p.2) := by
    have : (fun p : ℝ × ℝ => (Iio p.1).indicator (1 : ℝ → ℝ≥0∞) p.2)
        = {p : ℝ × ℝ | p.2 < p.1}.indicator 1 := by
      funext p; simp only [indicator, mem_Iio, mem_setOf_eq, Pi.one_apply]
    rw [this]
    exact measurable_one.indicator (measurableSet_lt measurable_snd measurable_fst)
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
  rw [lintegral_lintegral_swap (f := fun t r => (Iio t).indicator (1 : ℝ → ℝ≥0∞) r)
    hmeas.aemeasurable]
  have h2 : ∀ r ∈ A, ∫⁻ t in A, (Iio t).indicator (1 : ℝ → ℝ≥0∞) r ∂P.mu
      = ENNReal.ofReal (1 - P.g r) := by
    intro r hr
    have : (fun t => (Iio t).indicator (1 : ℝ → ℝ≥0∞) r) = (Ioi r).indicator 1 := by
      funext t; simp only [indicator, mem_Iio, mem_Ioi, Pi.one_apply]
    rw [this, lintegral_indicator_one measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi]
    have : Ioi r ∩ A = Ioc r 2 := by
      ext x; simp only [A, mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith [hr.1], h2⟩
    rw [this]; exact P.mu_Ioc (Ioc_subset_Icc_self hr)
  rw [setLIntegral_congr_fun hA h2]
  have hI : uIcc (1:ℝ) 2 = Icc 1 2 := uIcc_of_le (by norm_num)
  have iG : IntervalIntegrable (fun r => 1 - P.g r) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable; rw [hI]
    exact continuousOn_const.sub P.cont
  have hnn : 0 ≤ ∫ r in (1:ℝ)..2, (1 - P.g r) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u hu => by linarith [P.g_le_one hu])
  rw [intervalIntegral.integral_of_le (by norm_num)] at hnn ⊢
  have hae : 0 ≤ᵐ[volume.restrict (Ioc (1:ℝ) 2)] fun r => 1 - P.g r := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall (fun u hu => by
      show (0:ℝ) ≤ 1 - P.g u; linarith [P.g_le_one (Ioc_subset_Icc_self hu)])
  rw [ENNReal.ofReal_add (by linarith [P.g1_le_one]) hnn, ofReal_integral_eq_lintegral_ofReal iG.1 hae,
    P.mu_Ioc ⟨le_rfl, by norm_num⟩]
lemma measurable_win {n : ℕ} (D : ProcurementPoA.DeterministicCap.IndependentTypes n)
    (τ : ProcurementPoA.DeterministicCap.TieRule n) (σ : ProcurementPoA.DeterministicCap.MixedProfile n)
    (i : ProcurementPoA.DeterministicCap.Suppliers n) : Measurable (FirstPrice.win D τ σ i) := by
  unfold FirstPrice.win
  have : Measurable (fun q : ℝ × (ProcurementPoA.DeterministicCap.Suppliers n → ℝ) =>
      τ.select (fun j => -(Function.update q.2 i q.1 j)) {i}) :=
    (τ.select.measurable_coe (measurableSet_singleton i)).comp
      (measurable_pi_lambda _ (fun j => ((measurable_pi_apply j).comp (measurable_upd i)).neg))
  exact this.lintegral_prod_right'
lemma marg_lint (k : ℕ) (i : Fin (k + 3)) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (x i).1 * (τF k).select (fun j => -(x j).2) {i}
        ∂ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k)
      = ∫⁻ v, f v * FirstPrice.win (DF k) (τF k) (σF k) i (stratF k i v) ∂lawF k i := by
  rw [loss_marg (DF k) (τF k) (σF k) i f hf]
  show ∫⁻ p, f p.1 * FirstPrice.win (DF k) (τF k) (σF k) i p.2
      ∂(lawF k i ⊗ₘ Kernel.deterministic (stratF k i) (measurable_stratF k i)) = _
  have := lawF_prob k i
  have hm : Measurable (fun a : ℝ => (a, stratF k i a)) := measurable_id.prodMk (measurable_stratF k i)
  have hmF : Measurable (fun p : ℝ × ℝ => f p.1 * FirstPrice.win (DF k) (τF k) (σF k) i p.2) :=
    (hf.comp measurable_fst).mul ((measurable_win _ _ _ i).comp measurable_snd)
  rw [Measure.compProd_deterministic, lintegral_map hmF hm]
lemma win_bfun_one (k : ℕ) (i' : Fin (k + 2)) :
    FirstPrice.win (DF k) (τF k) (σF k) i'.succ (bfun 1) = 0 := by
  apply le_antisymm _ bot_le
  refine le_trans (winL_le k i' (bfun 1)) ?_
  have : margH (Iio (bfun 1)) = 0 := by
    unfold margH; rw [Measure.map_apply continuous_bfun.measurable measurableSet_Iio,
      PH.mu_bfun_Iio ⟨le_rfl, by norm_num⟩]
    exact PH.mu_Iio_one
  rw [this, zero_mul]; simp
lemma loss_low (k : ℕ) (i' : Fin (k + 2)) :
    ∫⁻ x, ENNReal.ofReal (1 - (x i'.succ).1) * (τF k).select (fun j => -(x j).2) {i'.succ}
        ∂ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k)
      = ENNReal.ofReal (Real.exp (-2) * Ek k) := by
  rw [marg_lint k i'.succ (fun v => ENNReal.ofReal (1 - v)) (ENNReal.measurable_ofReal.comp
    (measurable_const.sub measurable_id))]
  have hlaw : lawF k i'.succ = Measure.map phiL (PL k).mu := by
    unfold lawF; simp [Fin.succ_ne_zero]
  have hstrat : stratF k i'.succ = stratL := by unfold stratF; simp [Fin.succ_ne_zero]
  have hmF : Measurable (fun v : ℝ => ENNReal.ofReal (1 - v) *
      FirstPrice.win (DF k) (τF k) (σF k) i'.succ (stratL v)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
      ((measurable_win _ _ _ _).comp measurable_stratL)
  rw [hlaw, hstrat, lintegral_map hmF continuous_phiL.measurable]
  have hae : (fun t => ENNReal.ofReal (1 - phiL t) *
      FirstPrice.win (DF k) (τF k) (σF k) i'.succ (stratL (phiL t)))
      =ᵐ[(PL k).mu] (Ioc (1:ℝ) 2).indicator (fun t => ENNReal.ofReal (Real.exp (-2) * t)) := by
    filter_upwards [(PL k).ae_mem] with t ht
    have hs : stratL (phiL t) = bfun t := by unfold stratL; rw [tinv_phiL ht]
    rw [hs]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      rw [win_bfun_one, mul_zero, indicator_of_notMem (by simp)]
    · have hmem : t ∈ Ioc (1:ℝ) 2 := ⟨h, ht.2⟩
      rw [indicator_of_mem hmem]
      have hfin : FirstPrice.win (DF k) (τF k) (σF k) i'.succ (bfun t) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [win_eq]; exact win_le_one _ _ _)
      have heq : FirstPrice.win (DF k) (τF k) (σF k) i'.succ (bfun t)
          = ENNReal.ofReal (Real.exp (2 * t - 4)) := by
        rw [← ENNReal.ofReal_toReal hfin]
        congr 1
        exact le_antisymm (winL_le_exp k i' ht) (winL_ge_exp k i' hmem)
      have hnn : 0 ≤ 1 - phiL t := by
        unfold phiL; have := Real.exp_pos (2 - 2 * t); nlinarith [ht.1]
      rw [heq, ← ENNReal.ofReal_mul hnn]
      congr 1
      unfold phiL
      rw [show 1 - (1 - t * Real.exp (2 - 2 * t)) = t * Real.exp (2 - 2 * t) by ring, mul_assoc,
        ← Real.exp_add]
      rw [show 2 - 2 * t + (2 * t - 4) = -2 by ring]; ring
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc]
  have : ∀ t, ENNReal.ofReal (Real.exp (-2) * t) = ENNReal.ofReal (Real.exp (-2)) * ENNReal.ofReal t :=
    fun t => ENNReal.ofReal_mul (Real.exp_pos _).le
  simp only [this]
  rw [lintegral_const_mul _ ENNReal.measurable_ofReal, Prof.layer]
  rfl
lemma typesF_sub (k : ℕ) (i : Fin (k + 3)) : typesF k i ⊆ Icc 0 1 := by
  have hk : (0:ℝ) < (k : ℝ) + 2 := by positivity
  have hk2 : (2:ℝ) ≤ (k : ℝ) + 2 := by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  unfold typesF; split_ifs
  · apply Icc_subset_Icc
    · have : 1 / ((k:ℝ) + 2) ≤ 1 := by rw [div_le_one hk]; linarith
      linarith
    · have : 0 ≤ cc / ((k:ℝ) + 2) := div_nonneg cc_pos.le hk.le
      linarith
  · apply Icc_subset_Icc le_rfl
    have := Real.exp_pos (-2); linarith
lemma loss_high (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal (1 - (x 0).1) * (τF k).select (fun j => -(x j).2) {0}
        ∂ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k)).toReal ≤ 1 / ((k : ℝ) + 2) := by
  have hP : IsProbabilityMeasure (ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k)) := by
    unfold ProcurementPoA.DeterministicCap.playLaw; infer_instance
  have h : ∫⁻ x, ENNReal.ofReal (1 - (x 0).1) * (τF k).select (fun j => -(x j).2) {0}
        ∂ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k)
      ≤ ∫⁻ _x, ENNReal.ofReal (1 / ((k : ℝ) + 2))
        ∂ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k) := by
    apply lintegral_mono_ae
    filter_upwards [play_ae_type (DF k) (σF k) 0] with x hx
    have hx' : (x 0).1 ∈ typesF k 0 := hx
    unfold typesF at hx'; simp only [if_true] at hx'
    calc ENNReal.ofReal (1 - (x 0).1) * (τF k).select (fun j => -(x j).2) {0}
        ≤ ENNReal.ofReal (1 - (x 0).1) := mul_le_of_le_one_right bot_le prob_le_one
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 2)) := ENNReal.ofReal_le_ofReal (by linarith [hx'.1])
  rw [lintegral_const, measure_univ, mul_one] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
lemma welfare_formula (k : ℕ) :
    (FirstPrice.welfare (DF k) (τF k) (σF k)).toReal
      = 1 - (∫⁻ x, ENNReal.ofReal (1 - (x 0).1) * (τF k).select (fun j => -(x j).2) {0}
        ∂ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k)).toReal
        - Real.exp (-2) * (((k : ℝ) + 2) * Ek k) := by
  rw [welfare_eq (DF k) (τF k) (σF k) (typesF_sub k), Fin.sum_univ_succ]
  simp only [loss_low]
  have hnn : 0 ≤ Real.exp (-2) * Ek k := by
    have := (Ek_bounds k).1
    have h2 : 0 ≤ pk k - 2 * pk k ^ 2 ∨ True := Or.inr trivial
    exact mul_nonneg (Real.exp_pos _).le (by
      unfold Ek
      have h1 : 0 ≤ 1 - (PL k).g 1 := by linarith [(PL k).g1_le_one]
      have h3 : 0 ≤ ∫ r in (1:ℝ)..2, (1 - (PL k).g r) :=
        intervalIntegral.integral_nonneg (by norm_num) (fun u hu => by linarith [(PL k).g_le_one hu])
      linarith)
  simp only [ENNReal.toReal_ofReal hnn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring
lemma ae_typeLaw (k : ℕ) :
    ∀ᵐ v ∂ProcurementPoA.DeterministicCap.typeLaw (DF k), ∀ j, v j ∈ typesF k j := by
  rw [ae_all_iff]; intro j
  rw [ae_iff]
  have hpre : {v : Fin (k + 3) → ℝ | ¬ v j ∈ typesF k j} = Function.eval j ⁻¹' (typesF k j)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply j) ((DF k).measurable_types j).compl]
  unfold ProcurementPoA.DeterministicCap.typeLaw
  rw [(measurePreserving_eval (DF k).law j).map_eq]
  exact lawF_conc k j
lemma opt_bounds (k : ℕ) :
    1 - 1 / ((k : ℝ) + 2) ≤ (FirstPrice.optimalWelfare (DF k)).toReal ∧
      (FirstPrice.optimalWelfare (DF k)).toReal ≤ 1 := by
  have hP : IsProbabilityMeasure (ProcurementPoA.DeterministicCap.typeLaw (DF k)) := by
    unfold ProcurementPoA.DeterministicCap.typeLaw; infer_instance
  have hup : FirstPrice.optimalWelfare (DF k) ≤ 1 := by
    unfold FirstPrice.optimalWelfare
    calc _ ≤ ∫⁻ _v, (1 : ℝ≥0∞) ∂ProcurementPoA.DeterministicCap.typeLaw (DF k) := by
          apply lintegral_mono_ae
          filter_upwards [ae_typeLaw k] with v hv
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          unfold FirstPrice.highest
          exact Finset.sup'_le _ _ (fun j _ => (typesF_sub k j (hv j)).2)
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hlo : ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) ≤ FirstPrice.optimalWelfare (DF k) := by
    unfold FirstPrice.optimalWelfare
    calc ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2))
        = ∫⁻ _v, ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2))
            ∂ProcurementPoA.DeterministicCap.typeLaw (DF k) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_typeLaw k] with v hv
          apply ENNReal.ofReal_le_ofReal
          have h0 := hv 0
          unfold typesF at h0; simp only [if_true] at h0
          unfold FirstPrice.highest
          exact le_trans h0.1 (Finset.le_sup' v (Finset.mem_univ 0))
  have hfin : FirstPrice.optimalWelfare (DF k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hup
  constructor
  · have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlo
    exact this
  · have := ENNReal.toReal_mono ENNReal.one_ne_top hup
    simpa using this
lemma inv_k2_le (k : ℕ) : 1 / ((k : ℝ) + 2) ≤ pk k := by
  unfold pk; apply one_div_le_one_div_of_le (by positivity); linarith
theorem main_tight :
    ∃ (N : ℕ → ℕ) (D : ∀ k, ProcurementPoA.DeterministicCap.IndependentTypes (N k))
      (τ : ∀ k, ProcurementPoA.DeterministicCap.TieRule (N k))
      (σ : ∀ k, ProcurementPoA.DeterministicCap.MixedProfile (N k)),
      (∀ k, ∀ i, (D k).types i ⊆ Set.Icc 0 1) ∧
      (∀ k, FirstPrice.IsBNE (D k) (τ k) (σ k)) ∧
      Filter.Tendsto (fun k => (FirstPrice.optimalWelfare (D k)).toReal) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun k => (FirstPrice.welfare (D k) (τ k) (σ k)).toReal) Filter.atTop
        (𝓝 (1 - ProcurementPoA.DeterministicCap.epsilon)) := by
  refine ⟨fun k => k + 2, DF, τF, σF, fun k i => typesF_sub k i, isBNE, ?_, ?_⟩
  · have hlo : Tendsto (fun k : ℕ => 1 - pk k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub pk_tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    · intro k
      have := (opt_bounds k).1
      have := inv_k2_le k
      simp only; linarith
    · intro k; exact (opt_bounds k).2
  · set a : ℕ → ℝ := fun k => (∫⁻ x, ENNReal.ofReal (1 - (x 0).1) *
        (τF k).select (fun j => -(x j).2) {0}
        ∂ProcurementPoA.DeterministicCap.playLaw (DF k) (σF k)).toReal with ha
    have ha0 : Tendsto a atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds pk_tendsto
      · intro k; exact ENNReal.toReal_nonneg
      · intro k; exact le_trans (loss_high k) (inv_k2_le k)
    have hw : (fun k => (FirstPrice.welfare (DF k) (τF k) (σF k)).toReal)
        = fun k => 1 - a k - Real.exp (-2) * (((k : ℝ) + 2) * Ek k) := by
      funext k; exact welfare_formula k
    show Tendsto (fun k => (FirstPrice.welfare (DF k) (τF k) (σF k)).toReal) atTop _
    rw [hw]
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub ha0).sub (Ek_tendsto.const_mul (Real.exp (-2)))
    unfold ProcurementPoA.DeterministicCap.epsilon
    simpa using this
end TFAux
theorem solution :
    ∃ (N : ℕ → ℕ) (D : ∀ k, ProcurementPoA.DeterministicCap.IndependentTypes (N k))
      (τ : ∀ k, ProcurementPoA.DeterministicCap.TieRule (N k))
      (σ : ∀ k, ProcurementPoA.DeterministicCap.MixedProfile (N k)),
      (∀ k, ∀ i, (D k).types i ⊆ Set.Icc 0 1) ∧
      (∀ k, FirstPrice.IsBNE (D k) (τ k) (σ k)) ∧
      Filter.Tendsto (fun k => (FirstPrice.optimalWelfare (D k)).toReal) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun k => (FirstPrice.welfare (D k) (τ k) (σ k)).toReal) Filter.atTop
        (nhds (1 - ProcurementPoA.DeterministicCap.epsilon)) :=
  TFAux.main_tight
