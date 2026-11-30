-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_budget_outside_all_light_ratios_130_with_low
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:14:30.418046+00:00
-- url     : https://prove2.me/submissions/ced437fc-adbb-4e3e-814a-5602c2443f73
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_84.hex_5d.Thm_HlawkaSchatten_DiagonalCutoff4_activation_light_ratios_wider_head_and_lower_exponent
import Theorems.hex_6f.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_sharp_light_budget_outside_light_ratios_wider_head_and_lower_exponent


open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction


theorem solution :
    ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(16/5:ℝ) →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ¬(w 1=w 2 ∧ w 2=w 3) →
        let q := p/(p-1)
        let K := cyclicConstant p
        let cap := w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
        cap < 2*(1-w 0) →
        (∀ i, cap < 1+2*w i) →
        ¬((11/4:ℝ)≤p ∧
          ((w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨
          (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨
          (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20)))) →
        ¬(p<(11/4:ℝ) ∧
          (w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100)) →
        ¬(p≤(11/4:ℝ) ∧
          ((w 2+w 3≤11/200 ∨ w 1+w 3≤11/200 ∨ w 2+w 1≤11/200) ∨
            ((197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0)))) →
        ¬((p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧
          (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨
        ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧
          ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) →
        ¬(p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i) →
        ¬(p≤(11/4:ℝ) ∧ ((w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) ∨
            (w 0≤47/100 ∧ (((w 2+w 3≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 2+w 3≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 1+w 3≤2/25 ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 1+w 3≤16/125 ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 2+w 1≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) ∨
                  (w 2+w 1≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)))))) →
        ¬(w 0≤47/100 ∧
          (((11/4:ℝ)≤p ∧ (w 2+w 3≤13/100 ∨ w 1+w 3≤13/100 ∨ w 2+w 1≤13/100)) ∨
           ((68/25:ℝ)≤p ∧ p≤11/4 ∧ (w 2+w 3≤21/200 ∨ w 1+w 3≤21/200 ∨ w 2+w 1≤21/200)))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hpU w hw mass half hLight unequal q K cap hCap hCapW old activation corners balanced high pair oldRatios
  by_cases gate : (((14/5:ℝ)≤p ∧ w 0≤49/100 ∧
          (w 2+w 3≤59/500 ∨ w 1+w 3≤59/500 ∨ w 2+w 1≤59/500)) ∨
         ((1357/500:ℝ)≤p ∧ p≤68/25 ∧ w 0≤47/100 ∧
          (w 2+w 3≤93/1000 ∨ w 1+w 3≤93/1000 ∨ w 2+w 1≤93/1000)))
  · exact HlawkaSchatten.DiagonalCutoff4.activation_light_ratios_wider_head_and_lower_exponent p hp hpU w hw mass half hLight unequal hCap hCapW old activation corners balanced high pair oldRatios gate
  · exact HlawkaSchatten.DiagonalCutoff4.sharp_light_budget_outside_light_ratios_wider_head_and_lower_exponent p hp hpU w hw mass half hLight unequal hCap hCapW old activation corners balanced high pair oldRatios gate

#print axioms solution
