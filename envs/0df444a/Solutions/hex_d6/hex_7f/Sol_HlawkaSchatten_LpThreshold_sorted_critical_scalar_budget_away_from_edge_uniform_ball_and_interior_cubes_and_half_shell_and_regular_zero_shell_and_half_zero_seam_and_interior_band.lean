-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell_and_regular_zero_shell_and_half_zero_seam_and_interior_band
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T13:00:11.26005+00:00
-- url     : https://prove2.me/submissions/af71c2cd-7701-4b49-8169-4d0ec8965bc3

import Theorems.hex_ae.hex_49.Thm_HlawkaSchatten_LpThreshold_critical_near_half_zero_weight_shell
import Theorems.hex_9b.hex_14.Thm_HlawkaSchatten_LpThreshold_sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell_and_regular_zero_shell_and_half_zero_seam_and_interior_band_and_near_half_zero_shell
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
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → 7/100<w 2+w 3 →
      (13/200 : ℝ)^2< (∑ i,(w i-1/4)^2) →
      ¬(∀ i,|w i-(![5/16, 3/10, 9/40, 13/80] : Fin 4 → ℝ) i|≤3/80) →
      ¬(∀ i,|w i-(![21/50, 11/50, 1/5, 4/25] : Fin 4 → ℝ) i|≤1/25) →
      w 0 < 1/2-sSup (U (w 3/(1-w 0)))/2 →
      ¬(R w ∧ w 3≤sSup Z/2) →
      ¬(w 3≤sSup T/2 ∧ 1/2-sSup T/2≤w 0) →
      ¬(3/8≤w 0 ∧ w 0≤23/50 ∧ 3/25≤w 3) → B w := by
  intro B U R Z T w hsum hpos h32 h21 h10 hquarter hhalf hedge hball hcentral hhigher hHalf hZero hSeam hBand
  let N := fun v : Fin 4 → ℝ => 47/97≤v 0/(1-v 3) ∧ 87/1250≤v 2/(1-v 3)
  let F := {d : ℝ | 0<d ∧ d≤1/4 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → v 0≤1/2 → N v → B v}
  by_cases hNear : N w ∧ w 3≤sSup F/2
  · obtain ⟨d,hd₀,hd₁,hd⟩ := HlawkaSchatten.LpThreshold.critical_near_half_zero_weight_shell
    have hdF : d∈F := ⟨hd₀,hd₁,fun v hv h₃ h₄ h₂₁ h₁₀ h₀ hn => hd v hv h₃ h₄ h₂₁ h₁₀ h₀ hn.1 hn.2⟩
    have hBound : BddAbove F := ⟨1/4,fun D hD => hD.2.1⟩
    have hWidth : 0<sSup F := hd₀.trans_le (le_csSup hBound hdF)
    obtain ⟨D,hD,hDD⟩ := exists_lt_of_lt_csSup ⟨d,hdF⟩
      (by linarith only [hWidth] : sSup F/2<sSup F)
    exact hD.2.2 w hsum hpos.le (hNear.2.trans hDD.le) h21 h10 hhalf.le hNear.1
  · exact HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell_and_regular_zero_shell_and_half_zero_seam_and_interior_band_and_near_half_zero_shell w hsum hpos h32 h21 h10 hquarter hhalf hedge hball hcentral hhigher
      hHalf hZero hSeam hBand hNear

#print axioms solution
