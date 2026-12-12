-- Prove2me | solution 1 for Helfgott.norm_typeII_le_637_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T03:44:21.828003+00:00
-- url     : https://prove2.me/submissions/e8d48c4b-a43c-4fd4-9462-996d676f3113
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_73.hex_41.Def_V2T38h_TIIReduction
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_7d.hex_8c.Thm_Helfgott_sum_vonMangoldt_nonprime_lt_book

set_option maxHeartbeats 1000000

open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt moebius)
open TernaryGoldbach.MinorArcs
open Helfgott

instance nprInputs : TernaryGoldbach.MinorArcs.NPRInputs :=
  ⟨fun {y} hy => Helfgott.sum_vonMangoldt_nonprime_lt_book hy⟩

theorem typeII_eq_book (α x : ℝ) (U V : ℕ) :
    TernaryGoldbach.MinorArcs.typeII α x U V = Helfgott.typeIIbook α x U V := by
  simp only [TernaryGoldbach.MinorArcs.typeII, Helfgott.typeIIbook,
    TernaryGoldbach.MinorArcs.e_eq_ebook, TernaryGoldbach.Helfgott.eta2, Helfgott.etaTwo]

theorem solution (α : ℝ) {x : ℝ} (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U) (hV : 2 ≤ V)
    (hVU : (V : ℝ) ≤ x / U) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume (V : ℝ) (x / U))
    (hbound : ∀ W ∈ Set.Icc (V : ℝ) (x / U),
      √(TernaryGoldbach.MinorArcs.S1 x U W) *
        (√(TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
        √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G W) :
    ‖typeIIbook α x U V‖ ≤ 4 * ∫ W in (V : ℝ)..x / U, G W := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  have hV0 : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hpt : ∀ W : ℝ, 0 < W → (W * G W) / W = G W := by
    intro W hW
    have hW0 : W ≠ 0 := ne_of_gt hW
    field_simp
  have hgint : IntervalIntegrable (fun W => (W * G W) / W) volume (V : ℝ) (x / U) := by
    refine (intervalIntegrable_congr ?_).2 hG
    intro W hW
    refine hpt W ?_
    have hmin : (0 : ℝ) < min (V : ℝ) (x / U) := lt_min hV0 (by linarith)
    exact lt_trans hmin hW.1
  have h := TernaryGoldbach.MinorArcs.norm_typeII_le (g := fun W => W * G W)
    α hx hU hV hVU hgint ?_
  swap
  · intro W hW
    exact hbound W hW
  have hdiv : (∫ W in (V : ℝ)..x / U, (W * G W) / W) = ∫ W in (V : ℝ)..x / U, G W := by
    apply intervalIntegral.integral_congr
    intro W hW
    refine hpt W ?_
    have hmin : (0 : ℝ) < min (V : ℝ) (x / U) := lt_min hV0 (by linarith)
    exact lt_of_lt_of_le hmin hW.1
  rw [hdiv] at h
  rwa [typeII_eq_book] at h
