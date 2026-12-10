-- Prove2me | solution 1 for Helfgott.cor_9_3_3_char_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T13:08:45.100339+00:00
-- url     : https://prove2.me/submissions/f259295b-336a-42b7-a457-fe138005e8ae

import Mathlib
import Definitions.hex_bd.hex_2f.Def_Helfgott_Cor933Final
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError

open MeasureTheory FourierTransform Real
open scoped BigOperators Classical

theorem fourier_e (n : ℕ) (t : ℝ) :
    fourier (n : ℤ) ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.e ((n : ℝ) * t) := by
  rw [fourier_coe_apply, TernaryGoldbach.e]
  congr 1
  push_cast
  ring

theorem Schar_bridge {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (t : ℝ) :
    Helfgott.Schar ψ a ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.Schar ψ a t := by
  unfold Helfgott.Schar TernaryGoldbach.Schar
  congr 1
  ext n
  rw [fourier_e n t]

theorem etaU_bridge (u : ℝ) : Helfgott.etaU u = TernaryGoldbach.MinorArcs.etaU u := by
  unfold Helfgott.etaU TernaryGoldbach.MinorArcs.etaU Helfgott.etaTwo TernaryGoldbach.Helfgott.eta2
  unfold Helfgott.phi TernaryGoldbach.Helfgott.phi
  rfl

theorem err933New_bridge (q : ℕ) (T0 δ x : ℝ) :
    TernaryGoldbach.MajorArcs.err933New q T0 δ x = Helfgott.err933New q T0 δ x := rfl

theorem solution {x : ℝ} (hx : (4 : ℝ) ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ}
    (hT0 : max (10 * π * |δ|) 50 ≤ T0) (hG : TernaryGoldbach.MajorArcs.GRHUpTo χ T0) :
    ‖Helfgott.Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * Helfgott.etaU (n / x) : ℝ) : ℂ))
        ((δ / x : ℝ) : AddCircle (1 : ℝ))‖ ≤ Helfgott.err933New q T0 δ x * x := by
  have heta : Helfgott.etaU = TernaryGoldbach.MinorArcs.etaU := funext etaU_bridge
  rw [heta, Schar_bridge]
  have main := TernaryGoldbach.MajorArcs.cor_9_3_3 (x := x) hx δ (q := q) χ hχ (T0 := T0) hT0 hG
  have hq1 : q ≠ 1 := ne_of_gt hq2
  rw [if_neg hq1, sub_zero] at main
  rw [show TernaryGoldbach.MajorArcs.err933N q T0 δ x = Helfgott.err933New q T0 δ x from by
    unfold TernaryGoldbach.MajorArcs.err933N
    rw [if_neg hq1]
    exact err933New_bridge q T0 δ x] at main
  exact main

