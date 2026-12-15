-- Prove2me | solution 1 for Helfgott.typeI1_first_book_free
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T00:52:48.868658+00:00
-- url     : https://prove2.me/submissions/d33acaa0-9293-4da6-9ef3-5a479d424a80

import Mathlib
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Definitions.hex_21.hex_39.Def_TGRZ_TG19_TypeI1First
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free

open MeasureTheory
open scoped BigOperators Classical

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖TernaryGoldbach.MinorArcs.typeILog α (T ^ 3) (Helfgott.U1book T (Helfgott.delta0book δ * q))‖ ≤
      3.8 * (2 * T ^ 3 / (Helfgott.delta0book δ * Nat.totient q)) +
        (Real.log (Helfgott.delta0book δ * q) + 2.96) * (2 * T ^ 3 / (Helfgott.delta0book δ * q)) + 0.014 * (T ^ 2 * √T) := by
  haveI hRam : Fact TernaryGoldbach.RamareMoebius :=
    ⟨fun x hx => Helfgott.ramare_moebius_book x hx⟩
  have hA : TernaryGoldbach.MinorArcs.Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2) :=
    ⟨hq1, hcop, hα, hδQ, hqQ⟩
  have h := TernaryGoldbach.MinorArcs.typeI1_first (α := α) (δ := δ) (T := T)
    (a := a) (q := q) hT hA hqT
  simpa [TernaryGoldbach.MinorArcs.U1, TernaryGoldbach.MinorArcs.delta0,
    Helfgott.U1book, Helfgott.delta0book] using h
