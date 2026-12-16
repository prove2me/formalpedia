-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.heat_holder_second_estimate
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:13.049192+00:00
-- url     : https://prove2.me/submissions/9364ba19-0230-41dc-adb9-e75fa2b03c71

import Definitions.hex_d4.hex_6f.Def_Chemotaxis_HigherDim_Existence_HeatEstimates
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- The Hölder norm dominates the Banach value norm when its seminorm is finite. -/
 lemma he_holder_value_le {θ : ℝ} {f : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f)) :
    ‖f‖ ≤ holderNorm Ω θ (ambient Ω f) := by
  have hs : 0 ≤ holderSeminorm Ω θ (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  unfold holderNorm
  rw [(supNorm_ambient Ω f).2]
  exact le_add_of_nonneg_right hs
/-- The heat equation and the semigroup law transfer the second-order size. -/
 lemma he_second_shift (H : NeumannHeat Ω φ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 ≤ t) (f : KFun Ω) :
    he_secondSize H (s + t) f = he_secondSize H s (H.op t f) := by
  have he : H.op (s + t) f = H.op s (H.op t f) := by
    rw [H.spec.add s t hs.le ht, ContinuousLinearMap.comp_apply]
  have hd := he_dt_of_op_eq H (add_pos_of_pos_of_nonneg hs ht) hs he
  unfold he_secondSize
  rw [he, hd]
/-- The second-order size is subadditive in the initial datum. -/
 lemma he_second_add (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (t : ℝ) (ht : 0 < t) (f g : KFun Ω) :
    he_secondSize H t (f + g) ≤ he_secondSize H t f + he_secondSize H t g := by
  have hf := (H.spec.classical f).1 t ht
  have hg := (H.spec.classical g).1 t ht
  have hc := he_c2_add hΩ hf hg
  have hd := norm_add_le (H.dt t f) (H.dt t g)
  unfold he_secondSize
  rw [map_add, map_add]
  linarith only [hc, hd]
/-- The exact heat family has a quantitative initial trace on Hölder data.
The Volterra correction contributes only a square-root error in the value norm. -/
 lemma he_holder_initial (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ τ K : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ K ∧
      ∀ t ∈ Ioc 0 τ, ∀ f : KFun Ω, HolderFinite Ω θ (ambient Ω f) →
        ‖H.op t f - f‖ ≤ K * t ^ (θ / 2) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨D⟩ := exists_parametrix_data hn hΩ
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, hsmall⟩ :=
    correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hτ1 : τ ≤ 1 := hτT.trans D.bounds.time_le_one
  have hsub : Ioc (0 : ℝ) τ ⊆ Ioc 0 D.T :=
    fun _ ht => ⟨ht.1, ht.2.trans hτT⟩
  have hsub' : Ioc (0 : ℝ) τ ⊆ Ioi 0 := fun _ ht => ht.1
  let A := D.CR / (1 - D.CR * Real.pi * Real.sqrt τ)
  have hA : 0 ≤ A := div_nonneg D.bounds.CR_nonneg (sub_pos.mpr hsmall).le
  obtain ⟨hQc, hQ⟩ := volterraQ_spec hτ D.bounds.CR_nonneg
    (D.bounds.R_continuous.mono hsub')
    (fun t ht => D.bounds.R_bound t (hsub ht)) hsmall
  have hZ : ∀ t ∈ Ioc 0 τ, ‖D.Z t‖ ≤ D.CZ * t ^ (-(0 : ℝ)) := by
    intro t ht
    simpa only [neg_zero, Real.rpow_zero, mul_one] using D.bounds.Z_bound t (hsub ht)
  have hQb : ∀ t ∈ Ioc 0 τ, ‖volterraQ D.R t‖ ≤ A * t ^ (-(1 / 2 : ℝ)) :=
    fun t ht => (hQ t ht).1
  have hconv := opConvolution_integrable_bound
    (A := D.Z) (B := volterraQ D.R) (T := τ)
    (a := D.CZ) (b := A) (p := 0) (q := 1 / 2)
    hτ D.bounds.CZ_nonneg hA (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (D.bounds.Z_continuous.mono hsub') hQc hZ hQb
  obtain ⟨K₀, hK₀, hinit⟩ := D.bounds.Z_holder_initial θ hθ0 hθ1
  let K := K₀ + D.CZ * A * 2
  have hKA : 0 ≤ D.CZ * A * 2 :=
    mul_nonneg (mul_nonneg D.bounds.CZ_nonneg hA) (by norm_num)
  refine ⟨τ, K, hτ, hτ1, add_nonneg hK₀ hKA, ?_⟩
  intro t ht f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := he_holder_value_le hf
  have ht1 : t ≤ 1 := ht.2.trans hτ1
  have hb := (hconv t ht).2
  rw [singularBeta_special_values.1] at hb
  have hexp : (1 : ℝ) - 0 - 1 / 2 = 1 / 2 := by norm_num
  rw [hexp] at hb
  have hp : t ^ (1 / 2 : ℝ) ≤ t ^ (θ / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by linarith only [hθ1])
  have hcorr : ‖opConvolution D.Z (volterraQ D.R) t f‖ ≤
      D.CZ * A * 2 * t ^ (θ / 2) * W := by
    calc
      _ ≤ ‖opConvolution D.Z (volterraQ D.R) t‖ * ‖f‖ :=
        (opConvolution D.Z (volterraQ D.R) t).le_opNorm f
      _ ≤ (D.CZ * A * 2 * t ^ (1 / 2 : ℝ)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ ≤ (D.CZ * A * 2 * t ^ (θ / 2)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hKA) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hWf
        (mul_nonneg hKA (Real.rpow_nonneg ht.1.le _))
  let J := heatFromParametrix hn hΩ D
  have he : H.op t f = correctedHeat D t f := by
    have hHJ := (neumannHeat_unique hn hΩ H J).1 t ht.1.le
    rw [hHJ]
    have hstep : t / ((1 : ℕ) : ℝ) ≤ correctionTime D.T D.CR := by
      simpa only [Nat.cast_one, div_one] using ht.2
    have hh := extendedHeat_subdivision hn hΩ D (k := 1)
      (by norm_num) ht.1.le hstep
    change extendedHeat (correctionTime D.T D.CR) (correctedHeat D) t f = _
    rw [hh]
    simp [opIterate]
  rw [he, correctedHeat, if_neg ht.1.ne', _root_.add_apply]
  calc
    _ = ‖(D.Z t f - f) + opConvolution D.Z (volterraQ D.R) t f‖ := by
      congr 1
      abel
    _ ≤ ‖D.Z t f - f‖ + ‖opConvolution D.Z (volterraQ D.R) t f‖ :=
      norm_add_le _ _
    _ ≤ K₀ * t ^ (θ / 2) * W + D.CZ * A * 2 * t ^ (θ / 2) * W :=
      add_le_add (hinit t (hsub ht) f hf) hcorr
    _ = K * t ^ (θ / 2) * W := by
      dsimp only [K]
      ring
end Chemotaxis.HigherDim.Existence
end
end

open MeasureTheory Set Filter Topology
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

theorem solution
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ ≤
        C * t ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨τ, K, hτ, hτ1, hK, htrace⟩ := he_holder_initial hn hΩ H hθ0 hθ1
  let a : ℝ := -1 + θ / 2
  let q : ℝ := (2 : ℝ) ^ a
  have ha : a < 0 := by dsimp only [a]; linarith only [hθ1]
  have hq : q < 1 := by
    calc
      q < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ha
      _ = 1 := Real.rpow_zero _
  have hqden : 0 < 1 - q := sub_pos.mpr hq
  let B₀ := B * (τ / 2) ^ (-(θ / 2))
  have hB₀ : 0 ≤ B₀ := mul_nonneg hB.le (Real.rpow_nonneg (by positivity) _)
  let C := B₀ + B * K / (1 - q) + 1
  have hfrac : 0 ≤ B * K / (1 - q) := div_nonneg (mul_nonneg hB.le hK) hqden.le
  have hC : 0 < C := by dsimp only [C]; linarith only [hB₀, hfrac]
  have hCB : B₀ ≤ C := by dsimp only [C]; linarith only [hfrac]
  have hCq : B * K + C * q ≤ C := by
    have hle : B * K / (1 - q) ≤ C := by
      dsimp only [C]
      linarith only [hB₀]
    have hh := (div_le_iff₀ hqden).mp hle
    nlinarith only [hh]
  refine ⟨C, hC, ?_⟩
  intro t ht f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := he_holder_value_le hf
  have hW : 0 ≤ W := (norm_nonneg f).trans hWf
  have hb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ g : KFun Ω,
      he_secondSize H s g ≤ B * s ^ (-1 : ℝ) * ‖g‖ :=
    fun s hs g => (hbasic s hs g).2
  have hbase : ∀ s ∈ Ioc (0 : ℝ) 1, τ / 2 ≤ s →
      he_secondSize H s f ≤ C * s ^ a * W := by
    intro s hs hlow
    have hpow : s ^ (-(θ / 2)) ≤ (τ / 2) ^ (-(θ / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith only [hθ0])
    have hpoweq : s ^ (-1 : ℝ) = s ^ a * s ^ (-(θ / 2)) := by
      rw [← Real.rpow_add hs.1]
      have he : a + -(θ / 2) = (-1 : ℝ) := by dsimp only [a]; ring
      rw [he]
    calc
      _ ≤ B * s ^ (-1 : ℝ) * ‖f‖ := hb s hs f
      _ ≤ B * s ^ (-1 : ℝ) * W :=
        mul_le_mul_of_nonneg_left hWf (mul_nonneg hB.le (Real.rpow_nonneg hs.1.le _))
      _ = B * s ^ (-(θ / 2)) * s ^ a * W := by rw [hpoweq]; ring
      _ ≤ B₀ * s ^ a * W := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le)
            (Real.rpow_nonneg hs.1.le _)) hW
      _ ≤ C * s ^ a * W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hs.1.le _)) hW
  have hstep : ∀ s ∈ Ioc (0 : ℝ) 1, s < τ / 2 →
      he_secondSize H (s + s) f ≤ C * (s + s) ^ a * W →
      he_secondSize H s f ≤ C * s ^ a * W := by
    intro s hs hlt hnext
    have hsτ : s ∈ Ioc (0 : ℝ) τ := ⟨hs.1, by linarith only [hlt, hτ]⟩
    have hsplit : he_secondSize H s f ≤
        he_secondSize H s (f - H.op s f) + he_secondSize H (s + s) f := by
      have hh := he_second_add hΩ H s hs.1 (f - H.op s f) (H.op s f)
      rw [sub_add_cancel, ← he_second_shift H s s hs.1 hs.1.le f] at hh
      exact hh
    have hdiff : ‖f - H.op s f‖ ≤ K * s ^ (θ / 2) * W := by
      rw [norm_sub_rev]
      exact htrace s hsτ f hf
    have hfirst : he_secondSize H s (f - H.op s f) ≤ (B * K) * s ^ a * W := by
      calc
        _ ≤ B * s ^ (-1 : ℝ) * ‖f - H.op s f‖ := hb s hs _
        _ ≤ B * s ^ (-1 : ℝ) * (K * s ^ (θ / 2) * W) :=
          mul_le_mul_of_nonneg_left hdiff (mul_nonneg hB.le (Real.rpow_nonneg hs.1.le _))
        _ = (B * K) * (s ^ (-1 : ℝ) * s ^ (θ / 2)) * W := by ring
        _ = _ := by rw [← Real.rpow_add hs.1]
    have hdouble : he_secondSize H (s + s) f ≤ C * q * s ^ a * W := by
      calc
        _ ≤ C * (s + s) ^ a * W := hnext
        _ = C * (2 * s) ^ a * W := by
          have he : s + s = 2 * s := by ring
          rw [he]
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hs.1.le]
          dsimp only [q]
          ring
    calc
      _ ≤ _ := hsplit
      _ ≤ (B * K) * s ^ a * W + C * q * s ^ a * W := add_le_add hfirst hdouble
      _ = (B * K + C * q) * s ^ a * W := by ring
      _ ≤ C * s ^ a * W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCq (Real.rpow_nonneg hs.1.le _)) hW
  have hind : ∀ j : ℕ, ∀ s ∈ Ioc (0 : ℝ) 1, τ / 2 ≤ (j : ℝ) * s →
      he_secondSize H s f ≤ C * s ^ a * W := by
    intro j
    induction j with
    | zero =>
      intro s _ hzero
      norm_num at hzero
      exfalso
      linarith only [hτ, hzero]
    | succ j ih =>
      intro s hs hj
      by_cases hlow : τ / 2 ≤ s
      · exact hbase s hs hlow
      have hlt : s < τ / 2 := lt_of_not_ge hlow
      have hjs : 1 ≤ j := by
        by_contra! hh
        have hj0 : j = 0 := by omega
        norm_num [hj0] at hj
        exact hlow hj
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjs
      have hs2 : s + s ∈ Ioc (0 : ℝ) 1 :=
        ⟨add_pos hs.1 hs.1, by linarith only [hlt, hτ1]⟩
      have hindex : τ / 2 ≤ (j : ℝ) * (s + s) := by
        rw [Nat.cast_succ] at hj
        nlinarith only [hj, mul_nonneg (sub_nonneg.mpr hjR) hs.1.le]
      exact hstep s hs hlt (ih (s + s) hs2 hindex)
  obtain ⟨j, hj⟩ := exists_nat_gt ((τ / 2) / t)
  have hj' : τ / 2 ≤ (j : ℝ) * t := ((div_lt_iff₀ ht.1).mp hj).le
  exact hind j t ht hj'
