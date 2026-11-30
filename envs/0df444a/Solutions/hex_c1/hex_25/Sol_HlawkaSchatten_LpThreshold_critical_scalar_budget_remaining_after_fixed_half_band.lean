-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_scalar_budget_remaining_after_fixed_half_band
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:09:47.038051+00:00
-- url     : https://prove2.me/submissions/cb934289-75a1-49f9-9a09-77855ea77b3d

import Theorems.hex_e4.hex_9f.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell
import Theorems.hex_ae.hex_49.Thm_HlawkaSchatten_LpThreshold_critical_near_half_zero_weight_shell
import Theorems.hex_17.hex_e5.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_half_weight_shell
import Theorems.hex_fc.hex_74.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_zero_weight_shell
import Theorems.hex_29.hex_72.Thm_HlawkaSchatten_LpThreshold_critical_scalar_budget_remaining_after_fixed_half_band_and_compact_interior
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

open Set
set_option autoImplicit false

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    let U := fun θ : ℝ => {d : ℝ | 0<d ∧ d≤1/25 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 1/2-d≤v 0 → v 0≤1/2 →
        (∀ i : Fin 3, θ*(1-v 0)≤v i.succ) → B v}
    let R := fun v : Fin 4 → ℝ =>
      1/10≤v 2/(1-v 3) ∧ v 0/(1-v 3)≤47/100
    let Z := {d : ℝ | 0<d ∧ d≤1/4 ∧ ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → R v → B v}
    let T := {d : ℝ | 0<d ∧ d≤1/100 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → v 2≤v 1 → 7/100<v 2+v 3 →
        0≤v 3 → v 3≤d → 1/2-d≤v 0 → v 0≤1/2 → B v}
    let N := fun v : Fin 4 → ℝ => 47/97≤v 0/(1-v 3) ∧ 87/1250≤v 2/(1-v 3)
    let F := {d : ℝ | 0<d ∧ d≤1/4 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → v 0≤1/2 → N v → B v}
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → 7/100<w 2+w 3 →
      (13/200 : ℝ)^2< (∑ i,(w i-1/4)^2) →
      ¬(∀ i,|w i-(![5/16, 3/10, 9/40, 13/80] : Fin 4 → ℝ) i|≤3/80) →
      ¬(∀ i,|w i-(![21/50, 11/50, 1/5, 4/25] : Fin 4 → ℝ) i|≤1/25) →
      w 0 < 1/2-sSup (U (w 3/(1-w 0)))/2 →
      ¬(R w ∧ w 3≤sSup Z/2) →
      ¬(w 3≤sSup T/2 ∧ 1/2-sSup T/2≤w 0) →
      ¬(3/8≤w 0 ∧ w 0≤23/50 ∧ 3/25≤w 3) →
      ¬(N w ∧ w 3≤sSup F/2) →
      ¬(29/100≤w 0 ∧ w 0≤49/100 ∧ 9/100≤w 3) →
      ¬(49/100≤w 0 ∧ 7/100≤w 3) → B w := by
  intro B U R Z T N F w hsum hpos h32 h21 h10 hquarter hhalf hedge hExtra0 hExtra1 hExtra2 hExtra3 hExtra4 hExtra5 hExtra6 hExtra7 hExtra8 hExtra9
  let A := {d : ℝ | 0<d ∧ d≤1/2500 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → v 0≤1/2 → 7/100<v 2+v 3 → B v}
  let δ := sSup A/2
  let η := sSup (U δ)/2
  have hA : ∃ d, d∈A := by
    obtain ⟨r,hr,_,HR⟩ := HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell
    obtain ⟨b,hb,_,HB⟩ := HlawkaSchatten.LpThreshold.critical_affine_wing_zero_weight_shell
    obtain ⟨n,hn,_,HN⟩ := HlawkaSchatten.LpThreshold.critical_near_half_zero_weight_shell
    let d : ℝ := min r (min b (min n (1/2500)))
    have hdr : d≤r := min_le_left _ _
    have hdb : d≤b := (min_le_right _ _).trans (min_le_left _ _)
    have hdn : d≤n := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdc : d≤1/2500 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨d,lt_min hr (lt_min hb (lt_min hn (by norm_num))),hdc,?_⟩
    intro v hs hr₀ hrd h21 h10 hhalf hedge
    have hm : 0<1-v 3 := by linarith only [hrd,hdc]
    have hmin : 87/1250≤v 2/(1-v 3) := by
      apply (le_div_iff₀ hm).mpr
      linarith only [hr₀,hedge,hrd,hdc]
    by_cases hR : R v
    · exact HR v hs hr₀ (hrd.trans hdr) h21 h10 hR
    by_cases hN : 47/97≤v 0/(1-v 3)
    · exact HN v hs hr₀ (hrd.trans hdn) h21 h10 hhalf hN hmin
    have hB : 9/20≤v 0/(1-v 3) := by
      by_contra! hLow
      apply hR
      have hW := (div_lt_iff₀ hm).mp hLow
      rw [Fin.sum_univ_four] at hs
      exact ⟨(le_div_iff₀ hm).mpr (by linarith only [hW,hs,h10]),hLow.le.trans (by norm_num)⟩
    exact HB v hs hr₀ (hrd.trans hdb) h21 h10 hB (lt_of_not_ge hN).le hmin hR
  obtain ⟨d,hd⟩ := hA
  have hBound : BddAbove A := ⟨1/2500,fun x hx => hx.2.1⟩
  have hSup : 0<sSup A := hd.1.trans_le (le_csSup hBound hd)
  have hδ : 0<δ := by dsimp [δ]; positivity
  by_cases hNear0 : w 3≤δ
  · obtain ⟨D,hD,hDD⟩ := exists_lt_of_lt_csSup ⟨d,hd⟩
      (show δ<sSup A by dsimp [δ]; linarith only [hSup])
    exact hD.2.2 w hsum hpos.le (hNear0.trans hDD.le) h21 h10 hhalf.le hedge
  by_cases hNearHalf : 1/2-η≤w 0
  · obtain ⟨a,ha₀,ha₁,ha⟩ := HlawkaSchatten.LpThreshold.positive_width_critical_half_weight_shell δ hδ
    have haU : a∈U δ := ⟨ha₀,ha₁,ha⟩
    have hTop : BddAbove (U δ) := ⟨1/25,fun D hD => hD.2.1⟩
    have hWidth : 0<sSup (U δ) := ha₀.trans_le (le_csSup hTop haU)
    obtain ⟨D,hD,hDD⟩ := exists_lt_of_lt_csSup ⟨a,haU⟩
      (show η<sSup (U δ) by dsimp [η]; linarith only [hWidth])
    have hSmall (i : Fin 3) : δ*(1-w 0)≤w i.succ := by
      have H := mul_le_mul_of_nonneg_left (show 1-w 0≤1 by linarith only [hquarter]) hδ.le
      rw [mul_one] at H
      have H' := H.trans (lt_of_not_ge hNear0).le
      fin_cases i
      · exact H'.trans (h32.trans h21)
      · exact H'.trans h32
      · exact H'
    exact hD.2.2 w hsum (by linarith only [hNearHalf,hDD]) hhalf.le hSmall
  exact HlawkaSchatten.LpThreshold.critical_scalar_budget_remaining_after_fixed_half_band_and_compact_interior w hsum hpos h32 h21 h10 hquarter hhalf hedge hExtra0 hExtra1 hExtra2 hExtra3 hExtra4 hExtra5 hExtra6 hExtra7 hExtra8 hExtra9 (lt_of_not_ge hNear0).le (lt_of_not_ge hNearHalf).le

#print axioms solution
