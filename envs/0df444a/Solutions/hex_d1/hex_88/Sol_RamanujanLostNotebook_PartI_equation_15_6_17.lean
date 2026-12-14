-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_15_6_17
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:32.016249+00:00
-- url     : https://prove2.me/submissions/c8b75c93-d4f3-40f3-85cd-819d3dd1d3e2

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Theorems.hex_a5.hex_f4.Thm_RamanujanLostNotebook_PartI_entry_15_4_1_b
import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_fe.hex_68.Def_RNotes_PartI_Chapter03_RRQuinticLambertBridge
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_15_6_17`

Title: Complete limit of the first order-five integral.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Equation 15.6.17, p. 346, eq. (15.6.17).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
open Filter Topology intervalIntegral Set
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)

private theorem ch15F_eq_qPochR (q : ℝ) (hq : |q| < 1) :
    ch15F q = qPochR q q := by
  change (RNotes.qPochhammerInfinity (q : ℂ) (q : ℂ)).re = _
  rw [← RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast q q hq, Complex.ofReal_re]

private theorem ch15F_cont (t : ℝ) (h : |t| < 1) : ContinuousAt ch15F t := by
  have hn : ‖(t : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have hd := RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hn
  exact hd.real_of_complex.continuousAt

/-- `(s;s)_∞ = exp (∑ log (1 - s^(n+1)))` for `0 ≤ s < 1`, with summability. -/
private theorem qPochR_self_eq_exp (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) :
    Summable (fun n : ℕ => Real.log (1 - s ^ (n + 1))) ∧
    qPochR s s = Real.exp (∑' n : ℕ, Real.log (1 - s ^ (n + 1))) := by
  have hfac : ∀ n : ℕ, 0 < 1 - s ^ (n + 1) := fun n => by
    have : s ^ (n + 1) < 1 := pow_lt_one₀ h0 h1 (Nat.succ_ne_zero n)
    linarith
  have hgeo : Summable (fun n : ℕ => s ^ (n + 1)) :=
    ((summable_geometric_of_lt_one h0 h1).mul_right s).congr (fun n => by ring)
  have hs : Summable (fun n : ℕ => Real.log (1 - s ^ (n + 1))) :=
    (Real.summable_log_one_add_of_summable hgeo.neg).congr
      (fun n => by simp only [sub_eq_add_neg])
  refine ⟨hs, ?_⟩
  rw [Real.rexp_tsum_eq_tprod hfac hs]
  show ∏' n : ℕ, (1 - s * s ^ n) = ∏' n : ℕ, (1 - s ^ (n + 1))
  exact tprod_congr (fun n => by ring)

/-- The Euler bound `f(t) ≤ (1-t) f(t^5)` for `0 ≤ t < 1`. -/
private theorem qPochR_le_mul (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    qPochR t t ≤ (1 - t) * qPochR (t^5) (t^5) := by
  have h50 : 0 ≤ t ^ 5 := pow_nonneg h0 5
  have h51 : t ^ 5 < 1 := pow_lt_one₀ h0 h1 (by norm_num)
  obtain ⟨hs, hE⟩ := qPochR_self_eq_exp t h0 h1
  obtain ⟨hs5, hE5⟩ := qPochR_self_eq_exp (t ^ 5) h50 h51
  have h1t : 0 < 1 - t := by linarith
  have hsplit : (∑' n : ℕ, Real.log (1 - t ^ (n + 1))) =
      Real.log (1 - t) + ∑' n : ℕ, Real.log (1 - t ^ (n + 2)) := by
    rw [hs.tsum_eq_zero_add]
    congr 1
    norm_num
  have hsg : Summable (fun n : ℕ => Real.log (1 - t ^ (n + 2))) :=
    ((summable_nat_add_iff 1).2 hs).congr (fun n => by
      show Real.log (1 - t ^ (n + 1 + 1)) = Real.log (1 - t ^ (n + 2))
      ring_nf)
  have hcmp : (∑' n : ℕ, Real.log (1 - t ^ (n + 2))) ≤
      ∑' n : ℕ, Real.log (1 - (t ^ 5) ^ (n + 1)) := by
    have key := Summable.tsum_le_tsum_of_inj
      (f := fun i : ℕ => -Real.log (1 - (t ^ 5) ^ (i + 1)))
      (g := fun c : ℕ => -Real.log (1 - t ^ (c + 2)))
      (fun i : ℕ => 5 * i + 3)
      (by intro a b hab; simp only at hab; omega)
      (fun c _ => neg_nonneg.mpr (Real.log_nonpos
        (by linarith [pow_le_one₀ h0 h1.le (n := c + 2)])
        (by linarith [pow_nonneg h0 (c + 2)])))
      (fun i => le_of_eq (by
        have hp : (t ^ 5) ^ (i + 1) = t ^ (5 * i + 3 + 2) := by
          rw [← pow_mul]; congr 1
        simp only [hp]))
      hs5.neg hsg.neg
    rw [tsum_neg, tsum_neg] at key
    linarith
  rw [hE, hE5, hsplit, Real.exp_add, Real.exp_log h1t]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp) h1t.le

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology intervalIntegral Set
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)
theorem solution  :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) volume 0 1 ∧
    Real.rpow 5 (3 / 4 : ℝ) * (∫ t in 0..1, ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) =
      2 * ch15Elliptic (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) 0 (Real.pi / 2) := by
  let g : ℝ → ℝ := fun t => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t
  -- Step 1: Euler bound.
  have hf_bound : ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < ch15F t ∧ ch15F t ≤ (1 - t) * ch15F (t ^ 5) ∧ ch15F t ≤ 1 - t := by
    intro t h0 h1
    have ht : |t| < 1 := by rwa [abs_of_nonneg h0]
    have ht5 : |t^5| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg t) ht (by norm_num)
    have hFt : ch15F t = qPochR t t := ch15F_eq_qPochR t ht
    have hF5 : ch15F (t^5) = qPochR (t^5) (t^5) := ch15F_eq_qPochR (t^5) ht5
    have hpos : 0 < qPochR t t := qPochR_pos t t ht ht
    have hle_mul : qPochR t t ≤ (1 - t) * qPochR (t^5) (t^5) := qPochR_le_mul t h0 h1
    have hle_one : qPochR (t^5) (t^5) ≤ 1 := by
      have h50 : 0 ≤ t ^ 5 := pow_nonneg h0 5
      have h51 : t ^ 5 < 1 := pow_lt_one₀ h0 h1 (by norm_num)
      obtain ⟨_, hE5⟩ := qPochR_self_eq_exp (t ^ 5) h50 h51
      rw [hE5, Real.exp_le_one_iff]
      exact tsum_nonpos (fun n => Real.log_nonpos
        (by linarith [pow_le_one₀ h50 h51.le (n := n + 1)])
        (by linarith [pow_nonneg h50 (n + 1)]))
    refine ⟨?_, ?_, ?_⟩
    · rw [hFt]; exact hpos
    · rw [hFt, hF5]; exact hle_mul
    · rw [hFt]
      calc qPochR t t ≤ (1 - t) * qPochR (t^5) (t^5) := hle_mul
        _ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hle_one (by linarith)
        _ = 1 - t := by ring
  -- Step 2: endpoint value and continuity on the closed interval.
  have hF1 : ch15F 1 = 0 := by
    simp [ch15F, eulerF, qPochInf]
  have hcont : ContinuousOn ch15F (Icc 0 1) := by
    intro t ht
    by_cases ht1 : t < 1
    · have habs : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact ht1
      exact (ch15F_cont t habs).continuousWithinAt
    · have ht_eq : t = 1 := by linarith [ht.2]
      subst ht_eq
      have h1s : Tendsto (fun s : ℝ => 1 - s) (𝓝[Icc 0 1] 1) (𝓝 0) := by
        have h : ContinuousWithinAt (fun s : ℝ => 1 - s) (Icc 0 1) 1 :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa [ContinuousWithinAt] using h
      have htend : Tendsto ch15F (𝓝[Icc 0 1] 1) (𝓝 0) := by
        apply squeeze_zero'
        · filter_upwards [self_mem_nhdsWithin] with s hs
          by_cases hs1 : s < 1
          · exact (hf_bound s hs.1 hs1).1.le
          · have hs_eq : s = 1 := by linarith [hs.2]
            rw [hs_eq, hF1]
        · filter_upwards [self_mem_nhdsWithin] with s hs
          by_cases hs1 : s < 1
          · exact (hf_bound s hs.1 hs1).2.2
          · have hs_eq : s = 1 := by linarith [hs.2]
            rw [hs_eq, hF1]
            norm_num
        · exact h1s
      rw [ContinuousWithinAt, hF1]
      exact htend
  have hInt : IntervalIntegrable g volume 0 1 := by
    have hr : IntervalIntegrable (fun t : ℝ => t ^ (-1/2:ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hp : ContinuousOn (fun x : ℝ => x^5) (Icc 0 1) := continuousOn_id.pow 5
    have hmaps : MapsTo (fun x : ℝ => x^5) (Icc 0 1) (Icc 0 1) := by
      intro x hx
      exact ⟨pow_nonneg hx.1 5, pow_le_one₀ hx.1 hx.2⟩
    have hF5 : ContinuousOn (fun x : ℝ => ch15F (x^5)) (Icc 0 1) :=
      hcont.comp hp hmaps
    have hc : ContinuousOn (fun t : ℝ => ch15F t^2 * ch15F (t^5)^2) (uIcc 0 1) := by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact (hcont.pow 2).mul (hF5.pow 2)
    apply (hr.continuousOn_mul hc).congr
    intro t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    change ch15F t^2*ch15F (t^5)^2*t^(-1/2:ℝ) = ch15F t^2*ch15F (t^5)^2/Real.sqrt t
    rw [show (-1/2:ℝ) = -(1/2) by ring, Real.rpow_neg ht.1.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  -- Step 3: the arctangent argument tends to π/2.
  have hangle : Tendsto (fun q : ℝ => 2 * Real.arctan
      (Real.rpow 5 (3 / 4 : ℝ) * Real.sqrt q * ch15F (q ^ 5) ^ 3 / ch15F q ^ 3))
      (𝓝[<] 1) (𝓝 Real.pi) := by
    set c : ℝ := Real.rpow 5 (3 / 4 : ℝ) with hc_def
    have hc_pos : 0 < c := by
      rw [hc_def]
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hu : Tendsto (fun q : ℝ => 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : ContinuousAt (fun q : ℝ => 1 - q) 1 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact sub_pos.mpr (by simpa using hq)
    have hinv : Tendsto (fun q : ℝ => (1 - q)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hu
    have hcube : Tendsto (fun q : ℝ => ((1 - q)⁻¹)^3) (𝓝[<] 1) atTop :=
      (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp hinv
    have hlower : Tendsto (fun q : ℝ => (c * (1/2)) * ((1 - q)⁻¹)^3) (𝓝[<] 1) atTop :=
      hcube.const_mul_atTop' (mul_pos hc_pos (by norm_num))
    have hA_atTop : Tendsto (fun q : ℝ => c * Real.sqrt q * ch15F (q^5)^3 / ch15F q^3)
        (𝓝[<] 1) atTop := by
      refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hlower
      filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (1/4:ℝ) < 1))] with q hq hq14
      have hq14' : (1/4:ℝ) ≤ q := hq14
      have hq0 : 0 ≤ q := le_trans (by norm_num) hq14'
      obtain ⟨hpos, hle_mul, hle_one⟩ := hf_bound q hq0 hq
      have hratio : (1 - q)⁻¹ ≤ ch15F (q^5) / ch15F q := by
        rw [inv_le_iff_one_le_mul₀' (by linarith : (0:ℝ) < 1 - q)]
        rw [← mul_div_assoc, le_div_iff₀ hpos]
        simpa using hle_mul
      have hratio3 : ((1 - q)⁻¹)^3 ≤ (ch15F (q^5) / ch15F q)^3 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : (0:ℝ) ≤ 1 - q)) hratio 3
      have hsqrt : (1/2 : ℝ) ≤ Real.sqrt q := by
        rw [Real.le_sqrt' (by norm_num : (0:ℝ) < 1/2)]
        norm_num
        exact hq14'
      have h1 : c * (1/2) * ((1-q)⁻¹)^3 ≤ c * Real.sqrt q * (ch15F (q^5)/ch15F q)^3 := by
        have h2 : c * (1/2) ≤ c * Real.sqrt q := mul_le_mul_of_nonneg_left hsqrt hc_pos.le
        exact mul_le_mul h2 hratio3
          (pow_nonneg (inv_nonneg.mpr (by linarith : (0:ℝ) ≤ 1 - q)) 3)
          (mul_nonneg hc_pos.le (Real.sqrt_nonneg q))
      calc c * (1/2) * ((1-q)⁻¹)^3 ≤ c * Real.sqrt q * (ch15F (q^5)/ch15F q)^3 := h1
        _ = c * Real.sqrt q * ch15F (q^5)^3 / ch15F q^3 := by
          rw [div_pow]
          ring
    have harctan : Tendsto (fun q : ℝ => Real.arctan
        (c * Real.sqrt q * ch15F (q^5)^3 / ch15F q^3)) (𝓝[<] 1) (𝓝 (Real.pi/2)) := by
      have h := Real.tendsto_arctan_atTop.comp hA_atTop
      exact h.mono_right inf_le_left
    have h2 := harctan.const_mul 2
    simpa [show (2:ℝ) * (Real.pi / 2) = Real.pi by ring] using h2
  -- Step 4: the integral tends to the complete integral.
  have hIntLimit : Tendsto (fun q : ℝ => ∫ t in (0:ℝ)..q, g t)
      (𝓝[<] 1) (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
    have hcontF : ContinuousWithinAt (fun q : ℝ => ∫ t in (0:ℝ)..q, g t) (Icc 0 1) 1 :=
      continuousWithinAt_primitive (measure_singleton 1) (by simpa using hInt)
    have hcontF' : ContinuousWithinAt (fun q : ℝ => ∫ t in (0:ℝ)..q, g t) (Ioo 0 1) 1 :=
      hcontF.mono Ioo_subset_Icc_self
    have hcontF'' : ContinuousWithinAt (fun q : ℝ => ∫ t in (0:ℝ)..q, g t) (Iio 1) 1 :=
      (continuousWithinAt_Ioo_iff_Iio (by norm_num : (0:ℝ) < 1)).mp hcontF'
    simpa [ContinuousWithinAt] using hcontF''
  -- Step 5: uniqueness of the two limits.
  have hEq : Real.rpow 5 (3 / 4 : ℝ) * (∫ t in (0:ℝ)..1, g t) =
      ch15Elliptic (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) 0 Real.pi := by
    set m : ℝ := 1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ) with hm_def
    have hs2 : (2:ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hε1 : (1:ℝ) < ch15Epsilon := by
      unfold ch15Epsilon; linarith [hs2]
    have hεpos : (0:ℝ) < ch15Epsilon := by linarith
    have hr_pos : 0 < Real.rpow 5 (-3 / 2 : ℝ) := by
      show (0:ℝ) < (5:ℝ) ^ (-3 / 2 : ℝ)
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt : Real.rpow 5 (-3 / 2 : ℝ) < 1 := by
      show (5:ℝ) ^ (-3 / 2 : ℝ) < 1
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hε5 : (1:ℝ) < ch15Epsilon ^ 5 := one_lt_pow₀ hε1 (by norm_num)
    have ha_pos : 0 < 1 / ch15Epsilon ^ 5 := one_div_pos.mpr (pow_pos hεpos 5)
    have ha_lt : 1 / ch15Epsilon ^ 5 < 1 := (div_lt_one (by linarith)).mpr hε5
    have hm_pos : 0 < m := by
      rw [hm_def]
      exact mul_pos ha_pos hr_pos
    have hm_lt_one : m < 1 := by
      rw [hm_def]
      exact mul_lt_one_of_nonneg_of_lt_one_left ha_pos.le ha_lt hr_lt.le
    have hcont_integrand : Continuous (fun phi : ℝ => 1 / Real.sqrt
        (1 - m * Real.sin phi ^ 2)) := by
      refine Continuous.div₀ continuous_const (by fun_prop) ?_
      intro phi
      have hs' : Real.sin phi ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq phi, sq_nonneg (Real.cos phi)]
      have hm := mul_le_mul_of_nonneg_left hs' hm_pos.le
      have hpos : 0 < 1 - m * Real.sin phi ^ 2 := by linarith [hm, hm_lt_one]
      exact ne_of_gt (Real.sqrt_pos.2 hpos)
    have hell_cont : Continuous fun b : ℝ => ch15Elliptic m 0 b := by
      unfold ch15Elliptic
      exact continuous_primitive (fun a b => hcont_integrand.intervalIntegrable a b) 0
    have hLHS : Tendsto (fun q : ℝ => Real.rpow 5 (3 / 4 : ℝ) * (∫ t in (0:ℝ)..q, g t))
        (𝓝[<] 1) (𝓝 (Real.rpow 5 (3 / 4 : ℝ) * (∫ t in (0:ℝ)..1, g t))) :=
      hIntLimit.const_mul _
    have hRHS : Tendsto (fun q : ℝ => ch15Elliptic m 0
        (2 * Real.arctan (Real.rpow 5 (3 / 4 : ℝ) * Real.sqrt q * ch15F (q ^ 5) ^ 3 / ch15F q ^ 3)))
        (𝓝[<] 1) (𝓝 (ch15Elliptic m 0 Real.pi)) :=
      hell_cont.continuousAt.tendsto.comp hangle
    have hEqFun : (fun q : ℝ => Real.rpow 5 (3 / 4 : ℝ) * (∫ t in (0:ℝ)..q, g t)) =ᶠ[𝓝[<] 1]
        (fun q : ℝ => ch15Elliptic m 0
          (2 * Real.arctan (Real.rpow 5 (3 / 4 : ℝ) * Real.sqrt q * ch15F (q ^ 5) ^ 3 / ch15F q ^ 3))) := by
      filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))] with q hq hq0
      have hq0' : (0:ℝ) ≤ q := hq0
      have h := (entry_15_4_1_b q hq0' hq).2
      rw [← hm_def] at h
      simpa [g] using h
    exact tendsto_nhds_unique_of_eventuallyEq hLHS hRHS hEqFun
  -- Step 6: symmetry of the complete elliptic integral.
  have hSym : ch15Elliptic (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) 0 Real.pi =
      2 * ch15Elliptic (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) 0 (Real.pi / 2) := by
    unfold ch15Elliptic
    have hs2 : (2:ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hε1 : (1:ℝ) < ch15Epsilon := by
      unfold ch15Epsilon; linarith [hs2]
    have hεpos : (0:ℝ) < ch15Epsilon := by linarith
    have hr_pos : 0 < Real.rpow 5 (-3 / 2 : ℝ) := by
      show (0:ℝ) < (5:ℝ) ^ (-3 / 2 : ℝ)
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt : Real.rpow 5 (-3 / 2 : ℝ) < 1 := by
      show (5:ℝ) ^ (-3 / 2 : ℝ) < 1
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hε5 : (1:ℝ) < ch15Epsilon ^ 5 := one_lt_pow₀ hε1 (by norm_num)
    have ha_pos : 0 < 1 / ch15Epsilon ^ 5 := one_div_pos.mpr (pow_pos hεpos 5)
    have ha_lt : 1 / ch15Epsilon ^ 5 < 1 := (div_lt_one (by linarith)).mpr hε5
    have hm_pos : 0 < 1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ) :=
      mul_pos ha_pos hr_pos
    have hm_lt_one : 1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ) < 1 :=
      mul_lt_one_of_nonneg_of_lt_one_left ha_pos.le ha_lt hr_lt.le
    have hcont_integrand : Continuous (fun phi : ℝ => 1 / Real.sqrt
        (1 - (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) * Real.sin phi ^ 2)) := by
      refine Continuous.div₀ continuous_const (by fun_prop) ?_
      intro phi
      have hs' : Real.sin phi ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq phi, sq_nonneg (Real.cos phi)]
      have hm := mul_le_mul_of_nonneg_left hs' hm_pos.le
      have hpos : 0 < 1 - (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) *
          Real.sin phi ^ 2 := by
        linarith [hm, hm_lt_one]
      exact ne_of_gt (Real.sqrt_pos.2 hpos)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
      (hcont_integrand.intervalIntegrable 0 (Real.pi / 2))
      (hcont_integrand.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hsub : (∫ phi in (Real.pi/2)..Real.pi,
        1 / Real.sqrt (1 - (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) * Real.sin phi ^ 2)) =
        ∫ phi in (0:ℝ)..(Real.pi/2),
          1 / Real.sqrt (1 - (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) * Real.sin phi ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun x : ℝ => 1 / Real.sqrt
          (1 - (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) * Real.sin x ^ 2))
        (a := Real.pi/2) (b := Real.pi) Real.pi
      rw [show Real.pi - Real.pi = 0 by ring,
        show Real.pi - Real.pi/2 = Real.pi/2 by ring] at hcomp
      rw [← hcomp]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [Real.sin_pi_sub]
    rw [hsub]
    ring
  exact ⟨hInt, by rw [hEq, hSym]⟩

