-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.integ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:55.11224+00:00
-- url     : https://prove2.me/submissions/528cc6c9-4af5-49a8-9dec-c5679df12bf1

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_60.hex_e1.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_unit
import Theorems.hex_75.hex_2f.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_peel1
import Theorems.hex_2d.hex_86.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_poly_expand
import Theorems.hex_cd.hex_87.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Dv_expand
import Theorems.hex_76.hex_7c.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_unit_add_C
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
section Good
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
private theorem algebraMap_powerSeries_eq_C (c : LL) : algebraMap LL (PowerSeries LL) c = C c := by
  first
  | rfl
  | simp
  | exact PowerSeries.algebraMap_apply' c
private theorem coeff_eq_zero_of_isUnit_of_coeff_mul_eq_zero {u E : PowerSeries LL} (hu : IsUnit u) {n : ℕ}
    (h : ∀ i < n, coeff i (u * E) = 0) : ∀ i < n, coeff i E = 0 := by
  intro i hi
  have hE : E = ↑hu.unit⁻¹ * (u * E) := by rw [← mul_assoc, hu.val_inv_mul, one_mul]
  rw [hE, coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq => ?_
  have hpq' : pq.1 + pq.2 = i := by
    first
    | exact Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    | simpa using hpq
  rw [h pq.2 (by omega), mul_zero]
end Good
section Div
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}
end Div
section Num
end Num
end Formalism.MainNotions.N.Ln34.LevelExpansions
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {yU yD : Z → PowerSeries LL} (HU : Dv ev O yU) (HD : Dv ev O yD) {zU zD : Z}
    {u u' : PowerSeries LL} (hyU : yU zU = X * u) (hu : IsUnit u) (hyD : yD zD = X * u')
    (hu' : IsUnit u') {δ : LL} (hδ : δ ≠ 0) (hUD : yU zD = yD zD + C δ) (a : A) (x a₂ : LL)
    (h b B : ℕ) (hb : b ≤ h) (hU : ∀ i, i + b < h → coeff i (ev zU a) = 0)
    (hD : ∀ i < h + B, coeff i (ev zD a) = x * coeff i ((C a₂ * yU zD * yD zD) ^ h)) :
    ∀ k < B, ∃ o : O, algebraMap O LL o = x * a₂ ^ h * (b.choose k : LL) * δ ^ (b - k) := by
  intro k hk
  obtain ⟨p, a₁, hp⟩ := HU.expand (h - b) a
  have hp0 : ∀ m < h - b, algebraMap O LL (p m) = 0 :=
    peel1 hyU hu (hp zU) (fun i hi => hU i (by omega))
  have hA : ∀ z, ev z a = yU z ^ (h - b) * ev z a₁ := by
    intro z
    rw [hp z, Finset.sum_eq_zero (fun m hm => by rw [hp0 m (Finset.mem_range.mp hm), map_zero, zero_mul]), zero_add]
  obtain ⟨q, a₃, hq⟩ := HD.expand (h + B) a₁
  obtain ⟨P, hP⟩ : ∃ P : Polynomial LL,
      P = Polynomial.C (x * a₂ ^ h) * (Polynomial.X + Polynomial.C δ) ^ b * Polynomial.X ^ h := ⟨_, rfl⟩
  obtain ⟨GT, hGT⟩ := poly_expand (yD zD) (h + B) P
  have hPt : Polynomial.aeval (yD zD) P = C (x * a₂ ^ h) * yU zD ^ b * yD zD ^ h := by
    rw [hP, hUD]
    first
    | (simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_powerSeries_eq_C]; done)
    | (simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_powerSeries_eq_C]; ring)
  have hsU : IsUnit (yU zD) := by rw [hUD]; exact unit_add_C hyD hδ
  have key : yU zD ^ (h - b) * Polynomial.aeval (yD zD) P = C x * (C a₂ * yU zD * yD zD) ^ h := by
    rw [hPt]
    have hsp : yU zD ^ (h - b) * yU zD ^ b = yU zD ^ h := by rw [← pow_add, Nat.sub_add_cancel hb]
    calc yU zD ^ (h - b) * (C (x * a₂ ^ h) * yU zD ^ b * yD zD ^ h)
        = C (x * a₂ ^ h) * (yU zD ^ (h - b) * yU zD ^ b) * yD zD ^ h := by ring
      _ = C x * (C a₂ * yU zD * yD zD) ^ h := by rw [hsp, map_mul, map_pow]; ring
  have hE0 : ∀ i < h + B, coeff i (ev zD a₁ - Polynomial.aeval (yD zD) P) = 0 :=
    coeff_eq_zero_of_isUnit_of_coeff_mul_eq_zero (hsU.pow (h - b)) (fun i hi => by
      rw [mul_sub, ← hA zD, key, map_sub, coeff_C_mul, hD i hi, sub_self])
  have hEexp : ev zD a₁ - Polynomial.aeval (yD zD) P
      = ∑ m ∈ range (h + B), C (algebraMap O LL (q m) - P.coeff m) * yD zD ^ m + yD zD ^ (h + B) * (ev zD a₃ - GT) := by
    have hs2 : ∑ m ∈ range (h + B), C (algebraMap O LL (q m) - P.coeff m) * yD zD ^ m
        = ∑ m ∈ range (h + B), C (algebraMap O LL (q m)) * yD zD ^ m - ∑ m ∈ range (h + B), C (P.coeff m) * yD zD ^ m := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [map_sub, sub_mul]
    rw [hs2, hq zD, hGT]
    ring
  have hc : algebraMap O LL (q (h + k)) - P.coeff (h + k) = 0 :=
    peel1 hyD hu' hEexp hE0 (h + k) (by omega)
  refine ⟨q (h + k), ?_⟩
  rw [sub_eq_zero] at hc
  rw [hc, hP, add_comm h k, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  ring
end Formalism.MainNotions.N.Ln34.LevelExpansions
