-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.thermal_initialization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:30.983945+00:00
-- url     : https://prove2.me/submissions/b2763580-f309-44a1-bc31-339ae0a4b7fb

import Theorems.hex_6f.hex_9c.Thm_ScalablePassiveQRAM_Device_algorithm_hybrid
import Theorems.hex_a5.hex_aa.Thm_ScalablePassiveQRAM_Device_thermal_aux_density
import Theorems.hex_71.hex_44.Thm_ScalablePassiveQRAM_Device_thermal_query_channel
import Theorems.hex_49.hex_39.Thm_ScalablePassiveQRAM_Device_thermal_one_query
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device.ThermGlue
open ScalablePassiveQRAM.Device
local instance thGlueDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thGlueDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

/-- the ε-consequence of the thermal bound -/
lemma thermal_eps (F m ε x : ℝ) (hF : 0 < F) (hm : 0 < m) (hε : 0 < ε)
    (hx : x ≥ Real.log F + 2*Real.log (4*m/ε)) :
    min 2 (4*m*Real.sqrt (F * Real.exp (-x))) ≤ ε := by
  refine (min_le_right _ _).trans ?_
  set a := 4*m/ε with ha_def
  have ha : 0 < a := by positivity
  have hval : Real.exp (Real.log F + 2*Real.log a) = F * a^2 := by
    have h2 : (2:ℝ) * Real.log a = Real.log (a^2) := by rw [Real.log_pow]; norm_num
    rw [h2, ← Real.log_mul hF.ne' (by positivity), Real.exp_log (by positivity)]
  have hexp : Real.exp (-x) ≤ (F * a^2)⁻¹ := by
    rw [← hval, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1 : F * Real.exp (-x) ≤ (a⁻¹)^2 := by
    calc F * Real.exp (-x) ≤ F * (F * a^2)⁻¹ := by gcongr
      _ = (a⁻¹)^2 := by field_simp
  have h2 : Real.sqrt (F * Real.exp (-x)) ≤ a⁻¹ := by
    calc Real.sqrt (F * Real.exp (-x)) ≤ Real.sqrt ((a⁻¹)^2) := Real.sqrt_le_sqrt h1
      _ = a⁻¹ := Real.sqrt_sq (by positivity)
  calc 4*m*Real.sqrt (F * Real.exp (-x)) ≤ 4*m*a⁻¹ := by gcongr
    _ = ε := by rw [ha_def]; field_simp

/-- log F_n + 2 log 16 + 2 log n ≤ ... for the uniform clauses -/
lemma log_footprint_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log (footprintSize n) ≤ Real.log 23 + 2 * Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (footprintSize n : ℝ) ≤ 23 * (n:ℝ)^2 := by
    simp only [footprintSize]; push_cast; nlinarith
  have hpos : (0:ℝ) < footprintSize n := by simp only [footprintSize]; positivity
  calc Real.log (footprintSize n) ≤ Real.log (23 * (n:ℝ)^2) := Real.log_le_log hpos h1
    _ = Real.log 23 + 2 * Real.log n := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring


theorem thermal_bound (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (hg : kappa n Ω < Δ) (D : Database n) (m w : ℕ) (hm : 1 ≤ m) (β : ℝ)
    (A : Algorithm n w m) :
    thermalError A Ω Δ β D ≤
      min 2 (4*m*Real.sqrt (footprintSize n * Real.exp (-β*(Δ-kappa n Ω)))) := by
  have h := (algorithm_hybrid A D (thermalQuery n Ω Δ D) (thermal_query_channel n Ω Δ D)
    (fun _ => thermalAux n Ω Δ β D) (fun _ _ => thermal_aux_density n Ω Δ β D)
    (fun _ => 4 * Real.sqrt (footprintSize n * Real.exp (-β * (Δ - kappa n Ω))))
    (fun k _ R _ _ η hη => by
      convert thermal_one_query n hn Ω Δ β hΩ (by linarith) D R η hη using 2)).1
  have hs : (∑ k ∈ Finset.range m, 4 * Real.sqrt (footprintSize n * Real.exp (-β * (Δ - kappa n Ω))))
      = 4*m*Real.sqrt (footprintSize n * Real.exp (-β*(Δ-kappa n Ω))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hs] at h
  unfold thermalError thermalAlgorithm
  convert h using 2

end ScalablePassiveQRAM.Device.ThermGlue

open ScalablePassiveQRAM.Device
local instance thGlue2Decidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thGlue2DecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution :
    (∀ (n : ℕ), 1 ≤ n → ∀ (Ω Δ β : ℝ), 0 < Ω → 0 < Δ-kappa n Ω →
      ∀ (D : Database n) (m w : ℕ), 1 ≤ m → ∀ A : Algorithm n w m,
        thermalError A Ω Δ β D ≤ min 2 (4*m*Real.sqrt (footprintSize n * Real.exp (-β*(Δ-kappa n Ω)))) ∧
        (∀ ε : ℝ, 0 < ε → β*(Δ-kappa n Ω) ≥ Real.log (footprintSize n) + 2*Real.log (4*m/ε) →
          thermalError A Ω Δ β D ≤ ε)) ∧
    (∀ (A a b g₀ : ℝ), 0 ≤ A → 0 ≤ a → 0 ≤ b → 0 < g₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (m w : ℕ), 1 ≤ m →
        ∀ (ε T Ω Δ : ℝ), 0 < ε → ε < 1 → 0 < T → 0 < Ω →
          (m:ℝ) ≤ A*(n:ℝ)^a → ε⁻¹ ≤ A*(n:ℝ)^b → g₀ ≤ Δ-kappa n Ω →
          T ≤ c/Real.log n → ∀ (D : Database n) (alg : Algorithm n w m),
            thermalError alg Ω Δ (T⁻¹) D ≤ ε) := by
  refine ⟨?_, ?_⟩
  · intro n hn Ω Δ β hΩ hg D m w hm A
    have hth := ThermGlue.thermal_bound n hn Ω Δ hΩ (by linarith) D m w hm β A
    refine ⟨hth, fun ε hε hβ => hth.trans ?_⟩
    have hFpos : (0:ℝ) < footprintSize n := by simp only [footprintSize]; positivity
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have := ThermGlue.thermal_eps (footprintSize n) m ε (β*(Δ-kappa n Ω)) hFpos (by linarith) hε hβ
    simpa [neg_mul] using this
  · -- uniform polynomial clause
    intro Acst a b g₀ hA ha hb hg₀
    set A' := max 0 (Real.log Acst) with hA'
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set K := 11 + 2*a + 2*b + 4*A'/Real.log 2 with hK
    have hA'0 : 0 ≤ A' := le_max_left _ _
    have hKpos : 0 < K := by positivity
    refine ⟨g₀ / K, by positivity, ?_⟩
    intro n hn m w hm ε T Ω Δ hε hε1 hT hΩ hmA hεA hgap hTle D alg
    have hn1 : 1 ≤ n := by omega
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0:ℝ) < n := by linarith
    have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hlognpos : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hFpos : (0:ℝ) < footprintSize n := by simp only [footprintSize]; positivity
    have hth := ThermGlue.thermal_bound n hn1 Ω Δ hΩ (by linarith) D m w hm (T⁻¹) alg
    refine hth.trans ?_
    -- bound the required exponent
    have hApos : 0 < Acst := by
      by_contra h; push Not at h
      have : Acst * (n:ℝ)^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    have hna : 0 < (n:ℝ)^a := by positivity
    have hnb : 0 < (n:ℝ)^b := by positivity
    have hmε : (m:ℝ)/ε ≤ Acst^2 * ((n:ℝ)^a * (n:ℝ)^b) := by
      rw [div_eq_mul_inv]
      calc (m:ℝ) * ε⁻¹ ≤ (Acst*(n:ℝ)^a) * (Acst*(n:ℝ)^b) := by
            apply mul_le_mul hmA hεA (by positivity) (by positivity)
        _ = Acst^2 * ((n:ℝ)^a * (n:ℝ)^b) := by ring
    have hlogmε : Real.log ((m:ℝ)/ε) ≤ 2*Real.log Acst + (a+b)*Real.log n := by
      calc Real.log ((m:ℝ)/ε) ≤ Real.log (Acst^2 * ((n:ℝ)^a * (n:ℝ)^b)) :=
            Real.log_le_log (by positivity) hmε
        _ = 2*Real.log Acst + (a+b)*Real.log n := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_rpow hnpos, Real.log_rpow hnpos]; push_cast; ring
    have hF : Real.log (footprintSize n) ≤ Real.log 23 + 2 * Real.log n := ThermGlue.log_footprint_le n hn
    have h23 : Real.log 23 ≤ 5 * Real.log 2 := by
      have e : Real.log ((2:ℝ)^5) = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log (4*m/ε) = 2 * Real.log 2 + Real.log (m/ε) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
    have hlA : Real.log Acst ≤ A' := le_max_right _ _
    have hA'n : A' ≤ A'/Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
    have hneed : Real.log (footprintSize n) + 2*Real.log (4*m/ε) ≤ K * Real.log n := by
      rw [h4]
      have e : K * Real.log n = 11 * Real.log n + 2*(a*Real.log n) + 2*(b*Real.log n)
          + 4*(A'/Real.log 2 * Real.log n) := by rw [hK]; ring
      have e2 : (a+b)*Real.log n = a*Real.log n + b*Real.log n := by ring
      rw [e]; rw [e2] at hlogmε
      linarith
    have key : T⁻¹*(Δ-kappa n Ω) ≥ Real.log (footprintSize n) + 2*Real.log (4*m/ε) := by
      have h1 : T * Real.log n ≤ g₀ / K := by rwa [le_div_iff₀ hlognpos] at hTle
      have h2 : T * Real.log n * K ≤ g₀ := by rwa [le_div_iff₀ hKpos] at h1
      have h3 : K * Real.log n ≤ T⁻¹ * g₀ := by
        rw [inv_mul_eq_div, le_div_iff₀ hT]
        calc K * Real.log n * T = T * Real.log n * K := by ring
          _ ≤ g₀ := h2
      have h4' : T⁻¹ * g₀ ≤ T⁻¹ * (Δ - kappa n Ω) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      linarith
    have := ThermGlue.thermal_eps (footprintSize n) m ε (T⁻¹*(Δ-kappa n Ω)) hFpos (by linarith) hε key
    simpa [neg_mul] using this
