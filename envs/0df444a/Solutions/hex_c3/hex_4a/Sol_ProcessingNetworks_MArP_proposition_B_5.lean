-- Prove2me | solution 1 for ProcessingNetworks.MArP.proposition_B_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:08:51.120474+00:00
-- url     : https://prove2.me/submissions/701bec09-2744-49e1-b126-d53dff18bbcb

import Mathlib
import Definitions.hex_f9.hex_f4.Def_ProcessingNetworks_Stability_StabilityConditions
import Definitions.hex_40.hex_b7.Def_ProcessingNetworks_MArP_IsUniformlyIntegrable
import Definitions.hex_7f.hex_50.Def_ProcessingNetworks_MArP_arrivalProcess
import Definitions.hex_77.hex_4c.Def_ProcessingNetworks_MArP_arrivalRate

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ProcessingNetworks.MArP.E7

namespace F4

open Real
open scoped Nat

lemma pk_succ (r : ℝ≥0) (n : ℕ) :
    exp (-(r:ℝ)) * (r:ℝ) ^ (n + 1) / ((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ) =
      (r:ℝ) * (exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ)) := by
  rw [Nat.factorial_succ]; push_cast
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma hs1 (r : ℝ≥0) : HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ) * (n : ℝ)) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left (r:ℝ)
  rw [mul_one] at h
  refine h.congr_fun ?_
  intro n
  have := pk_succ r n
  push_cast at this ⊢
  linarith

lemma hs2 (r : ℝ≥0) : HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ) * ((n : ℝ) * ((n:ℝ) - 1)))
    ((r:ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp [Finset.sum_range_succ]
  have h := (hasSum_one_poissonMeasure r).mul_left ((r:ℝ) ^ 2)
  rw [mul_one] at h
  refine h.congr_fun ?_
  intro n
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma hs_sq (r : ℝ≥0) : HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ) * (n : ℝ) ^ 2)
    ((r:ℝ) ^ 2 + r) := by
  refine ((hs2 r).add (hs1 r)).congr_fun ?_
  intro n; ring

lemma real_of_nat_limit (f : ℝ → ℝ) (hmono : MonotoneOn f (Set.Ici 0)) (h0 : f 0 = 0) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 c)) :
    Tendsto (fun u : ℝ => f u / u) atTop (𝓝 c) := by
  have fnn : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => h0 ▸ hmono (le_refl (0:ℝ)) hx hx
  have hL : Tendsto (fun n : ℕ => f n / ((n:ℝ) + 1)) atTop (𝓝 c) := by
    have h1 := hc.mul (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    field_simp
  have hU : Tendsto (fun n : ℕ => f ((n:ℝ) + 1) / n) atTop (𝓝 c) := by
    have hs : Tendsto (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 c) :=
      hc.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_add (1:ℝ)
    have h1 := hs.mul h2
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    have : (n:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have hfl : Tendsto (fun u : ℝ => ⌊u⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL.comp hfl) (hU.comp hfl) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    simp only [Function.comp]
    have hu0 : 0 < u := by linarith
    have hm0 : (0:ℝ) ≤ ⌊u⌋₊ := Nat.cast_nonneg _
    have hmu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
    have hum : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hfm := fnn _ hm0
    calc f ⌊u⌋₊ / ((⌊u⌋₊ : ℝ) + 1) ≤ f ⌊u⌋₊ / u :=
          div_le_div_of_nonneg_left hfm hu0 hum.le
      _ ≤ f u / u := div_le_div_of_nonneg_right (hmono hm0 hu0.le hmu) hu0.le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    simp only [Function.comp]
    have hu0 : 0 < u := by linarith
    have hm1 : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr hu
    have hmu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
    have hum : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hfm := fnn ((⌊u⌋₊ : ℝ) + 1) (by positivity)
    calc f u / u ≤ f ((⌊u⌋₊ : ℝ) + 1) / u :=
          div_le_div_of_nonneg_right (hmono hu0.le (Set.mem_Ici.mpr (by positivity)) hum.le) hu0.le
      _ ≤ f ((⌊u⌋₊ : ℝ) + 1) / ⌊u⌋₊ := div_le_div_of_nonneg_left hfm (by linarith) hmu

lemma lintegral_sq_poisson (r : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ^ 2 ∂((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) =
      ENNReal.ofReal ((r:ℝ) ^ 2 + r) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  rw [poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  rw [← (hs_sq r).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs_sq r).summable]
  congr 1; funext n
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  rfl

lemma nat_slln {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℝ≥0) (N : Ω → ℝ → ℝ) (hN : RankBasedSDI.LoadBalancing.IsPoissonProcess ℙ r N) :
    ∀ᵐ ω, Tendsto (fun n : ℕ => N ω n / n) atTop (𝓝 (r : ℝ)) := by
  set X : ℕ → Ω → ℝ := fun i ω => N ω ((i:ℝ) + 1) - N ω i with hX
  have hind : iIndepFun X ℙ := by
    have h := hN.2.2.2.2.1.nat (t := fun i : ℕ => (i : ℝ≥0)) Nat.mono_cast
    convert h using 2 with i
    funext ω
    simp [hX]
  have hlaw : ∀ i, HasLaw (X i) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) ℙ := by
    intro i
    have h := hN.2.2.2.2.2 i ((i:ℝ) + 1) (Nat.cast_nonneg _) (by linarith)
    have e : ((i:ℝ) + 1 - i) = 1 := by ring
    rw [e, Real.toNNReal_one, mul_one] at h
    exact h
  have hi : Integrable (fun x : ℝ => x) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    rw [integrable_poissonMeasure_iff]
    refine (hs1 r).summable.congr fun n => ?_
    simp
  have hint : Integrable (X 0) ℙ := by
    rw [← (hlaw 0).map_eq] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable (hlaw 0).aemeasurable).mp hi
  have hmean : ℙ[X 0] = (r : ℝ) := by
    rw [(hlaw 0).integral_eq, integral_map (by fun_prop) (by fun_prop), integral_poissonMeasure]
    simpa [smul_eq_mul] using (hs1 r).tsum_eq
  have hsl := strong_law_ae X hint (fun i j hij => hind.indepFun hij)
    (fun i => ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩)
  filter_upwards [hsl] with ω hω
  rw [hmean] at hω
  refine hω.congr fun n => ?_
  have hsum : ∑ i ∈ Finset.range n, X i ω = N ω n := by
    have := Finset.sum_range_sub (fun i : ℕ => N ω (i : ℝ)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hN.1 ω, sub_zero] at this
    rw [← this]
  rw [hsum, smul_eq_mul, div_eq_inv_mul]
end F4

theorem poisson_slln {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℝ≥0) (N : Ω → ℝ → ℝ) (hN : RankBasedSDI.LoadBalancing.IsPoissonProcess ℙ r N) :
    ∀ᵐ ω, Tendsto (fun u : ℝ => N ω u / u) atTop (𝓝 (r : ℝ)) := by
  filter_upwards [F4.nat_slln r N hN] with ω hω
  exact F4.real_of_nat_limit (N ω) (hN.2.2.1 ω) (hN.1 ω) r hω

theorem poisson_sq {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℝ≥0) (N : Ω → ℝ → ℝ) (hN : RankBasedSDI.LoadBalancing.IsPoissonProcess ℙ r N)
    (u : ℝ) (hu : 0 ≤ u) :
    ∫⁻ ω, ENNReal.ofReal (N ω u) ^ 2 ≤ ENNReal.ofReal (((r : ℝ) * u) ^ 2 + (r : ℝ) * u) := by
  have hlaw := hN.2.2.2.2.2 0 u le_rfl hu
  have e : (fun ω => N ω u - N ω 0) = fun ω => N ω u := by
    funext ω; rw [hN.1 ω, sub_zero]
  rw [e, sub_zero] at hlaw
  rw [hlaw.lintegral_comp (f := fun x => ENNReal.ofReal x ^ 2) (by fun_prop),
    F4.lintegral_sq_poisson]
  have : ((r * Real.toNNReal u : NNReal) : ℝ) = (r:ℝ) * u := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hu]
  rw [this]

end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ProcessingNetworks.MArP.E7
namespace Glue

theorem ui_of_L2 {ι Ω : Type*} [MeasureSpace Ω] (X : ι → Ω → ℝ)
    (hm : ∀ i, AEMeasurable (X i) ℙ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hb : ∀ i, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ≤ C) : IsUniformlyIntegrable X := by
  refine ⟨hm, ?_⟩
  have key : ∀ a : ℝ, 0 < a → ∀ i,
      ∫⁻ ω, Set.indicator {ω | a < |X i ω|} (fun ω => ‖X i ω‖ₑ) ω ≤ C * (ENNReal.ofReal a)⁻¹ := by
    intro a ha i
    have hane : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using ha)
    calc ∫⁻ ω, Set.indicator {ω | a < |X i ω|} (fun ω => ‖X i ω‖ₑ) ω
        ≤ ∫⁻ ω, ‖X i ω‖ₑ ^ 2 * (ENNReal.ofReal a)⁻¹ := by
          refine lintegral_mono (fun ω => ?_)
          by_cases hω : a < |X i ω|
          · rw [Set.indicator_of_mem (by exact hω)]
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
              ← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [sq, mul_assoc]
            have : 1 ≤ |X i ω| * a⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ ha]; linarith
            nlinarith [abs_nonneg (X i ω)]
          · rw [Set.indicator_of_notMem (by exact hω)]; exact bot_le
      _ = (∫⁻ ω, ‖X i ω‖ₑ ^ 2) * (ENNReal.ofReal a)⁻¹ := lintegral_mul_const' _ _ hane
      _ ≤ C * (ENNReal.ofReal a)⁻¹ := by gcongr; exact hb i
  have hlim : Tendsto (fun a : ℝ => C * (ENNReal.ofReal a)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => (ENNReal.ofReal a)⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop
      simpa using this
    have := ENNReal.Tendsto.const_mul h1 (Or.inr hC)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact iSup_le (key a ha)

end Glue
end ProcessingNetworks.MArP.E7

end


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

open ProcessingNetworks.MArP in
theorem solution {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (lam : ℝ≥0) (hlam : 0 < lam) (E : Ω → ℝ → ℝ)
    (hE : RankBasedSDI.LoadBalancing.IsPoissonProcess ℙ lam E) (h : ℝ) (hh : 0 < h) :
    IsUniformlyIntegrable
      (fun (t : Set.Ici (1 : ℝ)) ω => (1 / (t : ℝ)) * E ω ((t : ℝ) * h)) := by
  refine ProcessingNetworks.MArP.E7.Glue.ui_of_L2 _ (fun t => ?_)
    (ENNReal.ofReal (((lam : ℝ) * h) ^ 2 + (lam : ℝ) * h)) ENNReal.ofReal_ne_top (fun t => ?_)
  · obtain ⟨t, ht1⟩ := t
    have ht0 : (0 : ℝ) ≤ t * h := mul_nonneg (le_trans zero_le_one ht1) hh.le
    have hl := (hE.2.2.2.2.2 0 (t * h) le_rfl ht0).aemeasurable
    have e : (fun ω => E ω (t * h) - E ω 0) = fun ω => E ω (t * h) := by
      funext ω; rw [hE.1 ω, sub_zero]
    rw [e] at hl
    exact hl.const_mul _
  · obtain ⟨t, ht1⟩ := t
    simp only
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
    have hu0 : (0 : ℝ) ≤ t * h := mul_nonneg ht0.le hh.le
    have hnn : ∀ ω, 0 ≤ E ω (t * h) := by
      intro ω
      obtain ⟨k, hk⟩ := hE.2.1 ω (t * h) hu0
      rw [hk]; exact Nat.cast_nonneg k
    have hpt : ∀ ω, ‖(1 / t) * E ω (t * h)‖ₑ ^ 2 =
        ENNReal.ofReal ((1 / t) ^ 2) * ENNReal.ofReal (E ω (t * h)) ^ 2 := by
      intro ω
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (by positivity) (hnn ω)),
        ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow (by positivity)]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal ((1 / t) ^ 2) * ∫⁻ ω, ENNReal.ofReal (E ω (t * h)) ^ 2
        ≤ ENNReal.ofReal ((1 / t) ^ 2) *
            ENNReal.ofReal (((lam : ℝ) * (t * h)) ^ 2 + (lam : ℝ) * (t * h)) := by
          gcongr
          exact ProcessingNetworks.MArP.E7.poisson_sq lam E hE (t * h) hu0
      _ ≤ ENNReal.ofReal (((lam : ℝ) * h) ^ 2 + (lam : ℝ) * h) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e : (1 / t) ^ 2 * (((lam : ℝ) * (t * h)) ^ 2 + (lam : ℝ) * (t * h)) =
              ((lam : ℝ) * h) ^ 2 + (lam : ℝ) * h / t := by
            field_simp
          rw [e]
          have : (lam : ℝ) * h / t ≤ (lam : ℝ) * h := div_le_self (by positivity) ht1
          linarith
