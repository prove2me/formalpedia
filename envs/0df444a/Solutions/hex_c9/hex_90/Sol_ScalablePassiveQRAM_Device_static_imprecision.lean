-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.static_imprecision
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:39:40.053738+00:00
-- url     : https://prove2.me/submissions/71088040-7785-46d0-a149-f7bde8044020

import Theorems.hex_8d.hex_9e.Thm_ScalablePassiveQRAM_Device_static_query_bound
import Theorems.hex_f6.hex_ae.Thm_ScalablePassiveQRAM_Device_parameter_bounds
import Theorems.hex_38.hex_66.Thm_ScalablePassiveQRAM_Device_device_counts
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STATGlue
open ScalablePassiveQRAM.Device
local instance statGlueDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance statGlueDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem ext_card (n : ℕ) (x : Address n) :
    (extendedFootprint n x).card = (footprint n x).card + 3*n + 3 := by
  classical
  have h1 : (extendedFootprint n x).card = ∑ q : ExtendedQubit n, if q ∈ extendedFootprint n x then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; simp
  have h2 : (footprint n x).card = ∑ q : Qubit n, if q ∈ footprint n x then 1 else 0 := by
    simp [Finset.sum_ite_mem]
  rw [h1, h2]
  simp only [Fintype.sum_sum_type]
  simp [extendedFootprint, footprint]
  ring

lemma foldl_max_le (l : List ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ v ∈ l, v ≤ B) :
    l.foldl max 0 ≤ B := by
  suffices ∀ (l : List ℝ) (a : ℝ), a ≤ B → (∀ v ∈ l, v ≤ B) → l.foldl max a ≤ B from
    this l 0 hB h
  intro l
  induction l with
  | nil => intro a ha _; simpa using ha
  | cons v t ih =>
    intro a ha hv
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hv v (by simp))) (fun u hu => hv u (by simp [hu]))

lemma le_foldl_max (l : List ℝ) : 0 ≤ l.foldl max 0 := by
  suffices ∀ (l : List ℝ) (a : ℝ), a ≤ l.foldl max a by exact this l 0
  intro l
  induction l with
  | nil => intro a; simp
  | cons v t ih => intro a; simp only [List.foldl_cons]; exact (le_max_left a v).trans (ih _)

lemma length_le (n : ℕ) (hn : 1 ≤ n) (hL : length n = 2*n^2+4*n+3) :
    (length n : ℝ) ≤ 9*(n:ℝ)^2 := by
  have : length n ≤ 9*n^2 := by rw [hL]; nlinarith
  exact_mod_cast this

lemma log_two_pow (n : ℕ) : Real.log ((2:ℝ)^n) = n * Real.log 2 := by
  rw [Real.log_pow]

lemma static_arith (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (L : ℝ) (hL : L ≤ 9*(n:ℝ)^2) (hL0 : 0 ≤ L) :
    2*(m:ℝ)*(m+1)*(Real.pi*L)*((10*n^2+14*n+12 : ℕ) + 3*n + 3) ≤
      100000 * (m:ℝ)^2 * (Real.log ((2:ℝ)^n))^4 := by
  rw [log_two_pow]
  have hlog : (0.69:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  push_cast
  have hF : (10*(n:ℝ)^2+14*n+12) + 3*n + 3 ≤ 42*(n:ℝ)^2 := by nlinarith
  have hl4 : (0.69:ℝ)^4 * (n:ℝ)^4 ≤ ((n:ℝ) * Real.log 2)^4 := by
    rw [mul_pow, mul_comm]; gcongr
  have hmm : (m:ℝ)+1 ≤ 2*m := by linarith
  have step1 : 2*(m:ℝ)*(m+1)*(Real.pi*L)*((10*(n:ℝ)^2+14*n+12) + 3*n + 3) ≤
      2*(m:ℝ)*(2*m)*(4*(9*(n:ℝ)^2))*(42*(n:ℝ)^2) := by
    have h1 : Real.pi*L ≤ 4*(9*(n:ℝ)^2) := by
      calc Real.pi*L ≤ 4*L := by gcongr
        _ ≤ 4*(9*(n:ℝ)^2) := by gcongr
    have hF0 : 0 ≤ (10*(n:ℝ)^2+14*n+12) + 3*n + 3 := by positivity
    gcongr
  calc _ ≤ 2*(m:ℝ)*(2*m)*(4*(9*(n:ℝ)^2))*(42*(n:ℝ)^2) := step1
    _ = 6048 * (m:ℝ)^2 * (n:ℝ)^4 := by ring
    _ ≤ 100000 * (m:ℝ)^2 * ((0.69:ℝ)^4 * (n:ℝ)^4) := by
        have : (0:ℝ) ≤ (m:ℝ)^2 * (n:ℝ)^4 := by positivity
        nlinarith
    _ ≤ 100000 * (m:ℝ)^2 * ((n:ℝ) * Real.log 2)^4 := by gcongr

end ScalablePassiveQRAM.Device.STATGlue

section
local instance statSolDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance statSolDecidableEq (a : Type) : DecidableEq a := Classical.decEq a
open ScalablePassiveQRAM.Device
theorem solution :
    (∀ (n : ℕ), 1 ≤ n → ∀ (Ω Δ : ℝ), 0 < Ω → ∀ (E : StaticErrors n),
      (∀ x : Address n, (extendedFootprint n x).card = footprintSize n+3*n+3) ∧
      branchWeight E ≤ (footprintSize n+3*n+3)*errorIncidence E ∧
      (∀ (m w : ℕ), 1 ≤ m → ∀ (D : Database n) (A : Algorithm n w m),
        staticError A E Ω Δ D ≤ min 2 (2*m*(m+1)*(Real.pi/Ω)*branchWeight E))) ∧
    (∀ Ω₀ : ℝ, 0 < Ω₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (Ω Δ : ℝ), Ω₀ ≤ Ω * (length n : ℝ) →
      ∀ (E : StaticErrors n) (m w : ℕ), 1 ≤ m → ∀ (D : Database n) (A : Algorithm n w m),
        staticError A E Ω Δ D ≤ C*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4 ∧
        (∀ ε : ℝ, 0 < ε → errorIncidence E ≤ c*ε/(m^2*(Real.log ((2:ℝ)^n))^4) →
          staticError A E Ω Δ D ≤ ε) ∧
        (∀ (d : ℕ) (δ ε : ℝ), 1 ≤ d → 0 < ε →
          (∀ q : ExtendedQubit n, (Finset.univ.filter fun α => q ∈ E.support α).card ≤ d) →
          (∀ α, E.bound α ≤ δ) → δ ≤ c*ε/(m^2*d*(Real.log ((2:ℝ)^n))^4) →
          staticError A E Ω Δ D ≤ ε)) := by
  refine ⟨?_, ?_⟩
  · intro n hn Ω Δ hΩ E
    obtain ⟨hfp, -, -, hbw⟩ := parameter_bounds n hn
    refine ⟨fun x => by rw [STATGlue.ext_card, hfp x], hbw E, ?_⟩
    intro m w hm D A
    exact static_query_bound n hn Ω Δ hΩ E D m w hm A
  · intro Ω₀ hΩ₀
    refine ⟨100000/Ω₀, Ω₀/100000, by positivity, by positivity, ?_⟩
    intro n hn Ω Δ hΩL E m w hm D A
    have hL : length n = 2*n^2+4*n+3 := (device_counts n hn).1
    have hLpos : (0:ℝ) < length n := by rw [hL]; positivity
    have hΩ : 0 < Ω := by
      by_contra h
      push Not at h
      have : Ω * (length n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hLpos.le
      linarith
    have hτ : Real.pi / Ω ≤ Real.pi * length n / Ω₀ := by
      rw [div_le_div_iff₀ hΩ hΩ₀]
      have := Real.pi_pos
      nlinarith
    obtain ⟨-, -, -, hbw⟩ := parameter_bounds n hn
    have hlam : 0 ≤ errorIncidence E := by unfold errorIncidence; exact STATGlue.le_foldl_max _
    have hW0 : 0 ≤ branchWeight E := by unfold branchWeight; exact STATGlue.le_foldl_max _
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hsi := static_query_bound n hn Ω Δ hΩ E D m w hm A
    have hb : staticError A E Ω Δ D ≤
        100000/Ω₀*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4 := by
      have ha := STATGlue.static_arith n m hn hm (length n) (STATGlue.length_le n hn hL) hLpos.le
      have hc0 : 0 ≤ 2*(m:ℝ)*(m+1) := by positivity
      calc staticError A E Ω Δ D
          ≤ 2*m*(m+1)*(Real.pi/Ω)*branchWeight E := hsi.trans (min_le_right _ _)
        _ ≤ 2*m*(m+1)*(Real.pi*length n/Ω₀)*branchWeight E := by gcongr
        _ ≤ 2*m*(m+1)*(Real.pi*length n/Ω₀)*((footprintSize n + 3*n+3)*errorIncidence E) := by
            gcongr; exact hbw E
        _ = (2*m*(m+1)*(Real.pi*length n)*((10*n^2+14*n+12 : ℕ) + 3*n + 3))*errorIncidence E/Ω₀ := by
            simp only [footprintSize]; push_cast; ring
        _ ≤ (100000 * (m:ℝ)^2 * (Real.log ((2:ℝ)^n))^4) * errorIncidence E/Ω₀ := by gcongr
        _ = 100000/Ω₀*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4 := by ring
    have hL4 : 0 < (Real.log ((2:ℝ)^n))^4 := by
      rw [STATGlue.log_two_pow]
      have := Real.log_pos (by norm_num : (1:ℝ) < 2)
      have : (0:ℝ) < n := by exact_mod_cast hn
      positivity
    have hc : ∀ ε : ℝ, 0 < ε → errorIncidence E ≤ Ω₀/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4) →
        staticError A E Ω Δ D ≤ ε := by
      intro ε hε hle
      refine hb.trans ?_
      have hm2 : (0:ℝ) < m^2 := by positivity
      calc 100000/Ω₀*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4
          ≤ 100000/Ω₀*m^2*(Ω₀/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4))*(Real.log ((2:ℝ)^n))^4 := by
            gcongr
        _ = ε := by field_simp
    refine ⟨hb, hc, ?_⟩
    intro d δ ε hd hε hcardq hδ hδle
    apply hc ε hε
    have hpos : 0 < Ω₀/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4) := by positivity
    apply STATGlue.foldl_max_le _ _ hpos.le
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨q, -, rfl⟩ := hv
    by_cases hδ0 : 0 ≤ δ
    · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
      calc _ ≤ ∑ α, if q ∈ E.support α then δ else 0 := by
            apply Finset.sum_le_sum; intro α _; split_ifs <;> simp [hδ]
        _ = ((Finset.univ.filter fun α => q ∈ E.support α).card : ℝ) * δ := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
        _ ≤ (d:ℝ) * δ := by gcongr; exact_mod_cast hcardq q
        _ ≤ (d:ℝ) * (Ω₀/100000*ε/(m^2*d*(Real.log ((2:ℝ)^n))^4)) := by gcongr
        _ = Ω₀/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4) := by
            have : (0:ℝ) < d := by linarith
            field_simp
    · push Not at hδ0
      have hempty : ∀ α : Fin E.count, False := by
        intro α
        have h2 : 0 ≤ E.bound α := le_trans (norm_nonneg _) (E.norm_le α)
        linarith [hδ α]
      calc _ = (0:ℝ) := Finset.sum_eq_zero (fun (α : Fin E.count) _ => (hempty α).elim)
        _ ≤ _ := hpos.le
end
