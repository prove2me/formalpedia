-- Prove2me | solution 1 for FactorialHypergraph.card_prime_values_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:20:07.294876+00:00
-- url     : https://prove2.me/submissions/76cd8633-20bb-45e9-8a81-ea5764cfae45

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Theorems.hex_68.hex_73.Thm_FactorialHypergraph_sieve_bound_single
import Theorems.hex_0b.hex_f3.Thm_FactorialHypergraph_sum_rootCount_sieveDivisors_le
import Theorems.hex_2a.hex_a4.Thm_FactorialHypergraph_div_log_le_aux
import Theorems.hex_f1.hex_05.Thm_FactorialHypergraph_combine_terms_aux
import Theorems.hex_52.hex_05.Thm_FactorialHypergraph_card_Tset_le
import Theorems.hex_ed.hex_3d.Thm_FactorialHypergraph_hFactor_nonneg
import Theorems.hex_e0.hex_9a.Thm_FactorialHypergraph_le_card_Tset
import Theorems.hex_aa.hex_6e.Thm_FactorialHypergraph_sieveProduct_le


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.sqrt L →
      ∀ a : ℕ, a < m → m ∣ fq a →
        (((Tset L m a).filter (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
          ≤ C * ((L : ℝ) * hFactor m / ((m : ℝ) * Real.log L)
                + Real.sqrt ((L : ℝ) / (m : ℝ)) * Real.log L) := by
  classical
  obtain ⟨Cs, hCs, hsieve⟩ := sieve_bound_single hs
  obtain ⟨C₂, hC₂, hV⟩ := sieveProduct_le
  refine ⟨Cs * (160 * C₂ + 4), by positivity, 2 ^ 170, ?_⟩
  intro L hL m hm hmsq a ham hdvd
  have hLR : (2:ℝ)^(170:ℕ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL0 : (0:ℝ) < (L:ℝ) := lt_of_lt_of_le (by positivity) hLR
  have hmR1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmR0 : (0:ℝ) < (m:ℝ) := by linarith
  have hsq85 : (2:ℝ)^(85:ℕ) ≤ Real.sqrt L := by
    rw [show ((2:ℝ)^(85:ℕ)) = Real.sqrt ((2:ℝ)^(170:ℕ)) by
      rw [show ((2:ℝ)^(170:ℕ)) = ((2:ℝ)^(85:ℕ))^2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hLR
  have hsqle : Real.sqrt L ≤ (L:ℝ)/(m:ℝ) := by
    have := div_le_div_of_nonneg_left hL0.le hmR0 hmsq
    rwa [Real.div_sqrt] at this
  have h285 : (2:ℝ) ≤ (2:ℝ)^(85:ℕ) := by norm_num
  set HR := ((Tset L m a).card : ℝ) with hHRdef
  have hHRlow : Real.sqrt L - 1 ≤ HR := by
    have := le_card_Tset L m a hm ham
    linarith
  have hHRhigh : HR ≤ (L:ℝ)/(m:ℝ) + 1 := card_Tset_le L m a hm
  have hHR2 : HR ≤ 2 * (L:ℝ) / (m:ℝ) := by
    have h1 : (2:ℝ) ≤ (L:ℝ)/(m:ℝ) := by linarith
    have : (2:ℝ) * (L:ℝ) / (m:ℝ) = 2 * ((L:ℝ)/(m:ℝ)) := by ring
    rw [this]; linarith
  have hHR80 : (2:ℝ)^(80:ℕ) ≤ HR := by
    have h : (2:ℝ)^(80:ℕ) ≤ (2:ℝ)^(85:ℕ) - 1 := by norm_num
    linarith
  have hHR0 : (0:ℝ) < HR := lt_of_lt_of_le (by positivity) hHR80
  have hHR1 : (1:ℝ) ≤ HR := by
    have : (1:ℝ) ≤ (2:ℝ)^(80:ℕ) := by norm_num
    linarith
  -- the sieve parameters
  set z := HR ^ ((1:ℝ)/20) with hzdef
  set D := HR ^ ((1:ℝ)/2) with hDdef
  have hz16 : (16:ℝ) ≤ z := by
    have h1 : ((2:ℝ)^(80:ℕ)) ^ ((1:ℝ)/20) = 16 := by
      rw [← Real.rpow_natCast (2:ℝ) 80, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (16:ℝ) = ((2:ℝ)^(80:ℕ)) ^ ((1:ℝ)/20) := h1.symm
      _ ≤ z := Real.rpow_le_rpow (by positivity) hHR80 (by norm_num)
  have hz2 : (2:ℝ) ≤ z := by linarith
  have hLge2 : (2:ℝ) ≤ (L:ℝ) := by nlinarith [hLR]
  have hLmL : (L:ℝ)/(m:ℝ) ≤ (L:ℝ) := by rw [div_le_iff₀ hmR0]; nlinarith
  have hHRL : HR ≤ 2 * (L:ℝ) := by
    have : (2:ℝ) * (L:ℝ) / (m:ℝ) = 2 * ((L:ℝ)/(m:ℝ)) := by ring
    rw [this] at hHR2; linarith
  have hzL : z ≤ (L:ℝ) := by
    have h19 : (2:ℝ) ≤ (L:ℝ)^(19:ℕ) := by
      calc (2:ℝ) ≤ (2:ℝ)^(19:ℕ) := by norm_num
        _ ≤ (L:ℝ)^(19:ℕ) := by gcongr
    have hHRle : HR ≤ (L:ℝ)^(20:ℕ) := by nlinarith
    have heq : ((L:ℝ)^(20:ℕ)) ^ ((1:ℝ)/20) = (L:ℝ) := by
      rw [← Real.rpow_natCast (L:ℝ) 20, ← Real.rpow_mul hL0.le]
      norm_num
    calc z ≤ ((L:ℝ)^(20:ℕ)) ^ ((1:ℝ)/20) := Real.rpow_le_rpow hHR0.le hHRle (by norm_num)
      _ = (L:ℝ) := heq
  have hzD : z ^ (10:ℕ) = D := by
    rw [hzdef, hDdef, ← Real.rpow_natCast _ 10, ← Real.rpow_mul hHR0.le]
    norm_num
  have hDsqrt : D = Real.sqrt HR := by rw [hDdef, Real.sqrt_eq_rpow]
  have hD1 : (1:ℝ) ≤ D := by rw [hDsqrt]; exact Real.one_le_sqrt.mpr hHR1
  have hlogz : Real.log z = Real.log HR / 20 := by rw [hzdef, Real.log_rpow hHR0]; ring
  have hlogD : Real.log D = Real.log HR / 2 := by rw [hDdef, Real.log_rpow hHR0]; ring
  -- logarithmic estimates
  have hlogL100 : (100:ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^(170:ℕ)) hLR
    rw [Real.log_pow] at h
    have h2 := Real.log_two_gt_d9
    push_cast at h
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hhalf : Real.sqrt L / 2 ≤ HR := by
    have h2s : (2:ℝ) ≤ Real.sqrt L := by linarith
    linarith
  have hlogHRlow : Real.log L / 4 ≤ Real.log HR := by
    have h1 : Real.log (Real.sqrt L / 2) ≤ Real.log HR :=
      Real.log_le_log (by positivity) hhalf
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hL0.le] at h1
    linarith
  have hlogHRpos : (0:ℝ) < Real.log HR := by linarith
  have hlogHRnn : (0:ℝ) ≤ Real.log HR := hlogHRpos.le
  have hlogHRub : Real.log HR ≤ Real.log 2 + Real.log L := by
    have h := Real.log_le_log hHR0 hHRL
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  -- the sieve bound
  have hmain := hsieve L m a z D hm ham hdvd hz2 hzL (le_of_eq hzD)
  have hVb : sieveProduct m z ≤ C₂ * hFactor m / Real.log z := hV m hm z hz16
  have hrem := sum_rootCount_sieveDivisors_le m z D hD1
  -- main term
  have hkey : HR / Real.log HR ≤ 8 * ((L:ℝ)/((m:ℝ) * Real.log L)) :=
    div_log_le_aux hL0 hmR0 hHR2 hlogL100 hlogHRlow hlogHRpos
  have hhF : (0:ℝ) ≤ hFactor m := hFactor_nonneg
  have hmainterm : HR * sieveProduct m z
      ≤ 160 * C₂ * ((L:ℝ) * hFactor m / ((m:ℝ) * Real.log L)) := by
    have h1 : HR * sieveProduct m z ≤ HR * (C₂ * hFactor m / Real.log z) :=
      mul_le_mul_of_nonneg_left hVb hHR0.le
    have h2 : HR * (C₂ * hFactor m / Real.log z)
        = 20 * C₂ * hFactor m * (HR / Real.log HR) := by
      rw [hlogz]; field_simp
    have h3 : 20 * C₂ * hFactor m * (HR / Real.log HR)
        ≤ 20 * C₂ * hFactor m * (8 * ((L:ℝ)/((m:ℝ) * Real.log L))) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    have h4 : 20 * C₂ * hFactor m * (8 * ((L:ℝ)/((m:ℝ) * Real.log L)))
        = 160 * C₂ * ((L:ℝ) * hFactor m / ((m:ℝ) * Real.log L)) := by ring
    linarith [h1, h2.le, h2.ge, h3, h4.le, h4.ge]
  -- remainder term
  have hremterm : D * (1 + Real.log D) ≤ 4 * (Real.sqrt ((L:ℝ)/(m:ℝ)) * Real.log L) := by
    have hDle : D ≤ 2 * Real.sqrt ((L:ℝ)/(m:ℝ)) := by
      rw [hDsqrt]
      have h1 : Real.sqrt HR ≤ Real.sqrt (4 * ((L:ℝ)/(m:ℝ))) := by
        refine Real.sqrt_le_sqrt ?_
        have hh : (0:ℝ) ≤ (L:ℝ)/(m:ℝ) := by positivity
        have : (2:ℝ) * (L:ℝ) / (m:ℝ) = 2 * ((L:ℝ)/(m:ℝ)) := by ring
        rw [this] at hHR2
        linarith
      have h2 : Real.sqrt (4 * ((L:ℝ)/(m:ℝ))) = 2 * Real.sqrt ((L:ℝ)/(m:ℝ)) := by
        rw [show (4:ℝ) * ((L:ℝ)/(m:ℝ)) = 2^2 * ((L:ℝ)/(m:ℝ)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      linarith [h1, h2.le, h2.ge]
    have hlogDub : 1 + Real.log D ≤ 2 * Real.log L := by rw [hlogD]; linarith
    have h1 : (0:ℝ) ≤ 1 + Real.log D := by rw [hlogD]; linarith
    calc D * (1 + Real.log D) ≤ (2 * Real.sqrt ((L:ℝ)/(m:ℝ))) * (2 * Real.log L) :=
          mul_le_mul hDle hlogDub h1 (by positivity)
      _ = 4 * (Real.sqrt ((L:ℝ)/(m:ℝ)) * Real.log L) := by ring
  -- combine
  set X := (L:ℝ) * hFactor m / ((m:ℝ) * Real.log L) with hX
  set Y := Real.sqrt ((L:ℝ)/(m:ℝ)) * Real.log L with hY
  have hX0 : (0:ℝ) ≤ X := by rw [hX]; positivity
  have hY0 : (0:ℝ) ≤ Y := by rw [hY]; positivity
  have hfin : HR * sieveProduct m z
      + ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D), (rootCount d : ℝ)
      ≤ (160 * C₂ + 4) * (X + Y) := by
    exact combine_terms_aux hmainterm (hrem.trans hremterm) hX0 hY0 hC₂
  calc (((Tset L m a).filter (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
      ≤ Cs * (HR * sieveProduct m z
          + ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D),
              (rootCount d : ℝ)) := hmain
    _ ≤ Cs * ((160 * C₂ + 4) * (X + Y)) := mul_le_mul_of_nonneg_left hfin hCs.le
    _ = Cs * (160 * C₂ + 4) * (X + Y) := by ring
end FactorialHypergraph
