-- Prove2me | solution 1 for AMPLowDeg.RankOne.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:18:59.686903+00:00
-- url     : https://prove2.me/submissions/f1f79f46-eb6e-43ea-8770-3e4e903809b5

import Mathlib
import Definitions.hex_39.hex_a5.Def_AMPLowDeg_RankOne_Model
import Definitions.hex_20.hex_d3.Def_AMPLowDeg_RankOne_Potential
import Theorems.hex_e3.hex_2b.Thm_AMPLowDeg_RankOne_remark_1_4

open MeasureTheory ProbabilityTheory Filter Asymptotics

namespace AMPLD_Main
open AMPLowDeg.RankOne

theorem allMoments_of_subG (π : Measure ℝ) [IsProbabilityMeasure π] (K : ℝ)
    (hK : ∀ p : ℕ, 2 ≤ p → eLpNorm (fun x : ℝ => x) (p : ENNReal) π ≤
      ENNReal.ofReal (K * Real.sqrt p)) : AllMomentsFinite π := by
  intro p
  have hmem : ∀ q : ℕ, 2 ≤ q → MemLp (fun x : ℝ => x) (q : ENNReal) π := fun q hq =>
    ⟨measurable_id.aestronglyMeasurable, lt_of_le_of_lt (hK q hq) ENNReal.ofReal_lt_top⟩
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have h2 := hmem 2 le_rfl
    have h1 : MemLp (fun x : ℝ => x) (p : ENNReal) π :=
      h2.mono_exponent (by exact_mod_cast hp.le)
    interval_cases p
    · simp
    · simpa using (h1.integrable (by norm_num)).abs
  · have h := (hmem p hp).integrable_norm_pow (by omega)
    simpa [Real.norm_eq_abs] using h


theorem MD_le (π : Measure ℝ) [IsProbabilityMeasure π] (K : ℝ) (hK1 : 1 ≤ K)
    (hK : ∀ p : ℕ, 2 ≤ p → eLpNorm (fun x : ℝ => x) (p : ENNReal) π ≤
      ENNReal.ofReal (K * Real.sqrt p)) (D : ℕ) :
    MD π D ≤ 2 * K * Real.sqrt ((D : ℝ) + 1) := by
  have hs1 : 1 ≤ Real.sqrt ((D : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (x := 1) (y := (D:ℝ) + 1)
      (by have := Nat.cast_nonneg (α := ℝ) D; linarith)
    simpa using this
  have hsq : Real.sqrt (((4 * D + 2 : ℕ) : ℝ)) ≤ 2 * Real.sqrt ((D : ℝ) + 1) := by
    have : Real.sqrt (((4 * D + 2 : ℕ) : ℝ)) ≤ Real.sqrt (4 * ((D : ℝ) + 1)) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at this
    exact this
  unfold MD
  apply max_le
  · nlinarith
  · have h := hK (4 * D + 2) (by omega)
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h
    calc _ ≤ K * Real.sqrt (((4 * D + 2 : ℕ) : ℝ)) := h2
      _ ≤ K * (2 * Real.sqrt ((D : ℝ) + 1)) := by gcongr
      _ = _ := by ring

theorem const_le (K M : ℝ) (hK1 : 1 ≤ K) (D : ℕ) (hM0 : 0 ≤ M)
    (hM : M ≤ 2 * K * Real.sqrt ((D : ℝ) + 1)) (C₀ : ℝ) (hC : 60 ≤ C₀) :
    (2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * M ^ 16 ≤ (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) D; linarith
  have hM16 : M ^ 16 ≤ 2 ^ 16 * K ^ 16 * ((D : ℝ) + 1) ^ 8 := by
    calc M ^ 16 ≤ (2 * K * Real.sqrt ((D : ℝ) + 1)) ^ 16 := pow_le_pow_left₀ hM0 hM 16
      _ = 2 ^ 16 * K ^ 16 * (Real.sqrt ((D : ℝ) + 1) ^ 2) ^ 8 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith)]
  have hbase : (1 : ℝ) ≤ 2 * C₀ * K * ((D : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ 2 * C₀ := by linarith
    have h2 : (1 : ℝ) ≤ 2 * C₀ * K := one_le_mul_of_one_le_of_one_le h1 hK1
    exact one_le_mul_of_one_le_of_one_le h2 hD1
  have hrp : (2 * C₀ * K * ((D : ℝ) + 1)) ^ (60 : ℝ) ≤ (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ :=
    Real.rpow_le_rpow_of_exponent_le hbase hC
  rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrp
  refine le_trans ?_ hrp
  have hK60 : K ^ 16 ≤ K ^ 60 := pow_le_pow_right₀ hK1 (by norm_num)
  have hD56 : ((D : ℝ) + 1) ^ 56 ≤ ((D : ℝ) + 1) ^ 60 := pow_le_pow_right₀ hD1 (by norm_num)
  have hC60 : (120 : ℝ) ^ 60 ≤ (2 * C₀) ^ 60 := pow_le_pow_left₀ (by norm_num) (by linarith) 60
  calc (2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * M ^ 16
      ≤ 2 ^ 54 * ((D : ℝ) + 1) ^ 48 * (2 ^ 16 * K ^ 16 * ((D : ℝ) + 1) ^ 8) := by gcongr
    _ = 2 ^ 70 * K ^ 16 * ((D : ℝ) + 1) ^ 56 := by ring
    _ ≤ 120 ^ 60 * K ^ 60 * ((D : ℝ) + 1) ^ 60 := by
        have h0 : (2:ℝ) ^ 70 ≤ 120 ^ 60 := by norm_num
        have : (0:ℝ) ≤ K ^ 16 := by positivity
        have : (0:ℝ) ≤ ((D : ℝ) + 1) ^ 56 := by positivity
        calc (2:ℝ) ^ 70 * K ^ 16 * ((D : ℝ) + 1) ^ 56 ≤ 120 ^ 60 * K ^ 16 * ((D : ℝ) + 1) ^ 56 := by
              gcongr
          _ ≤ 120 ^ 60 * K ^ 60 * ((D : ℝ) + 1) ^ 60 := by gcongr
    _ ≤ (2 * C₀) ^ 60 * K ^ 60 * ((D : ℝ) + 1) ^ 60 := by gcongr
    _ = (2 * C₀ * K * ((D : ℝ) + 1)) ^ 60 := by ring

theorem geom_sum_le (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (D : ℕ) :
    ∑ g ∈ Finset.Icc 1 D, x ^ g ≤ 2 * x := by
  have key : ∀ D : ℕ, (1 - x) * ∑ g ∈ Finset.Icc 1 D, x ^ g = x - x ^ (D + 1) := by
    intro D
    induction D with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have hS : 0 ≤ ∑ g ∈ Finset.Icc 1 D, x ^ g := Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 := key D
  have hp : 0 ≤ x ^ (D + 1) := by positivity
  nlinarith

theorem sum_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (D : ℕ) :
    ∑ g ∈ Finset.Icc 1 D, a ^ g ≤ ∑ g ∈ Finset.Icc 1 D, b ^ g :=
  Finset.sum_le_sum fun g _ => pow_le_pow_left₀ ha hab g

theorem mmseLD_anti (π : Measure ℝ) (n : ℕ) {D D' : ℕ} (h : D ≤ D') :
    mmseLD π n D' ≤ mmseLD π n D := by
  unfold mmseLD
  exact biInf_mono fun f hf i => le_trans (hf i) h


theorem Y_bound (K : ℝ) (hK1 : 1 ≤ K) (d : ℕ) (n : ℕ) (hn : 1 ≤ n) (Dn : ℕ) (hd : d ≤ Dn + 1) :
    (2 * 60 * K * ((d : ℝ) + 1)) ^ (60 : ℝ) / n ≤
      (120 * K) ^ 60 * (((Dn : ℝ) + 2) / (n : ℝ) ^ ((1 : ℝ) / 60)) ^ 60 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (60 : ℕ) = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
  push_cast
  rw [hr]
  have hdle : (d : ℝ) + 1 ≤ (Dn : ℝ) + 2 := by
    have : (d : ℝ) ≤ (Dn : ℝ) + 1 := by exact_mod_cast hd
    linarith
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hnpos.le
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

theorem part_c (π : Measure ℝ) (K : ℝ) (hK1 : 1 ≤ K)
    (ha : ∀ n D : ℕ, 1 ≤ n → 1 ≤ D →
      ENNReal.ofReal (m2 π - qAMP π -
          ∑ g ∈ Finset.Icc 1 D, ((2 * 60 * K * ((D : ℝ) + 1)) ^ (60 : ℝ) / n) ^ g) ≤
        mmseLD π n D)
    (D : ℕ → ℕ) (hD : (fun n : ℕ => (D n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 60))) :
    ENNReal.ofReal (m2 π - qAMP π) ≤ liminf (fun n : ℕ => mmseLD π n (D n)) atTop := by
  have h2 : (fun _n : ℕ => (2 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 60)) := by
    rw [isLittleO_const_left]; right
    have : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 60)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact tendsto_norm_atTop_atTop.comp this
  have hu : Tendsto (fun n : ℕ => ((D n : ℝ) + 2) / (n : ℝ) ^ ((1 : ℝ) / 60)) atTop (nhds 0) :=
    (hD.add h2).tendsto_div_nhds_zero
  have hv : Tendsto (fun n : ℕ => (120 * K) ^ 60 *
      (((D n : ℝ) + 2) / (n : ℝ) ^ ((1 : ℝ) / 60)) ^ 60) atTop (nhds 0) := by
    simpa using (hu.pow 60).const_mul ((120 * K) ^ 60)
  set Y : ℕ → ℝ := fun n => (2 * 60 * K * ((max (D n) 1 : ℕ) + 1 : ℝ)) ^ (60 : ℝ) / n with hY
  have hY0 : ∀ n, 0 ≤ Y n := fun n => by
    simp only [hY]; apply div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hYt : Tendsto Y atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall hY0) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Y_bound K hK1 _ n hn (D n) (by omega)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : (0 : ℝ) < ε := hε
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal (m2 π - qAMP π) - ε ≤ mmseLD π n (D n) := by
    have e1 : ∀ᶠ n in atTop, Y n < 1 / 2 := hYt.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ n in atTop, Y n < ε / 2 := hYt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [e1, e2, eventually_ge_atTop 1] with n h1 h2 hn
    have hS := geom_sum_le (Y n) (hY0 n) h1.le (max (D n) 1)
    have hA := ha n (max (D n) 1) hn (le_max_right _ _)
    have hmono := mmseLD_anti π n (le_max_left (D n) 1)
    rw [tsub_le_iff_right]
    calc ENNReal.ofReal (m2 π - qAMP π)
        = ENNReal.ofReal ((m2 π - qAMP π - ∑ g ∈ Finset.Icc 1 (max (D n) 1), Y n ^ g) +
            ∑ g ∈ Finset.Icc 1 (max (D n) 1), Y n ^ g) := by ring_nf
      _ ≤ ENNReal.ofReal (m2 π - qAMP π - ∑ g ∈ Finset.Icc 1 (max (D n) 1), Y n ^ g) +
            ENNReal.ofReal (∑ g ∈ Finset.Icc 1 (max (D n) 1), Y n ^ g) := ENNReal.ofReal_add_le
      _ ≤ mmseLD π n (D n) + ENNReal.ofReal (ε : ℝ) := by
          gcongr
          · exact le_trans (by simpa [hY] using hA) hmono
          · linarith
      _ = mmseLD π n (D n) + ε := by rw [ENNReal.ofReal_coe_nnreal]
  have := le_liminf_of_le (f := atTop) (u := fun n => mmseLD π n (D n)) (by isBoundedDefault) hev
  exact tsub_le_iff_right.mp this

theorem part_a (π : Measure ℝ) [IsProbabilityMeasure π] (hmean : mean π ≠ 0)
    (K : ℝ) (hK1 : 1 ≤ K)
    (hK : ∀ p : ℕ, 2 ≤ p → eLpNorm (fun x : ℝ => x) (p : ENNReal) π ≤
      ENNReal.ofReal (K * Real.sqrt p)) :
    ∀ C₀ : ℝ, 60 ≤ C₀ → ∀ n D : ℕ, 1 ≤ n → 1 ≤ D →
      ENNReal.ofReal (m2 π - qAMP π -
          ∑ g ∈ Finset.Icc 1 D, ((2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n) ^ g) ≤
        mmseLD π n D := by
  intro C₀ hC n D hn hD
  have hR := remark_1_4 π hmean (allMoments_of_subG π K hK) n D hn hD
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hR
  have hM0 : 0 ≤ MD π D := le_trans zero_le_one (le_max_left _ _)
  have hc := const_le K (MD π D) hK1 D hM0 (MD_le π K hK1 hK D) C₀ hC
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∑ g ∈ Finset.Icc 1 D, ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * MD π D ^ 16 / n) ^ g ≤
      ∑ g ∈ Finset.Icc 1 D, ((2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n) ^ g :=
    sum_mono _ _ (by positivity) (div_le_div_of_nonneg_right hc hnpos.le) D
  linarith

theorem part_b (K : ℝ) (hK1 : 1 ≤ K) :
    ∀ C₀ : ℝ, 60 ≤ C₀ → ∀ n D : ℕ, 1 ≤ n → 1 ≤ D →
      (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ ≤ (n : ℝ) / 2 →
      ∑ g ∈ Finset.Icc 1 D, ((2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n) ^ g ≤
        2 * (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n := by
  intro C₀ hC n D hn hD hY
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have hC0 : (0:ℝ) ≤ C₀ := by linarith
  have hK0 : (0:ℝ) ≤ K := by linarith
  have h0 : 0 ≤ (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ := Real.rpow_nonneg (by positivity) _
  have hx : (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hnpos]; linarith
  have := geom_sum_le _ (div_nonneg h0 hnpos.le) hx D
  rwa [mul_div_assoc]

end AMPLD_Main

open AMPLD_Main AMPLowDeg.RankOne in
theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmean : mean π ≠ 0)
    (K : ℝ) (hK1 : 1 ≤ K)
    (hK : ∀ p : ℕ, 2 ≤ p → eLpNorm (fun x : ℝ => x) (p : ENNReal) π ≤
      ENNReal.ofReal (K * Real.sqrt p)) :
    (∀ C₀ : ℝ, 60 ≤ C₀ → ∀ n D : ℕ, 1 ≤ n → 1 ≤ D →
      ENNReal.ofReal (m2 π - qAMP π -
          ∑ g ∈ Finset.Icc 1 D, ((2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n) ^ g) ≤
        mmseLD π n D) ∧
    (∀ C₀ : ℝ, 60 ≤ C₀ → ∀ n D : ℕ, 1 ≤ n → 1 ≤ D →
      (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ ≤ (n : ℝ) / 2 →
      ∑ g ∈ Finset.Icc 1 D, ((2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n) ^ g ≤
        2 * (2 * C₀ * K * ((D : ℝ) + 1)) ^ C₀ / n) ∧
    (∀ D : ℕ → ℕ, (fun n : ℕ => (D n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 60)) →
      ENNReal.ofReal (m2 π - qAMP π) ≤ liminf (fun n : ℕ => mmseLD π n (D n)) atTop) := by
  have ha := part_a π hmean K hK1 hK
  exact ⟨ha, part_b K hK1, fun D hD => part_c π K hK1 (fun n D hn hD => ha 60 le_rfl n D hn hD) D hD⟩

