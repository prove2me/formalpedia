-- Prove2me | solution 1 for Helfgott.arcMass_le_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T08:39:04.469491+00:00
-- url     : https://prove2.me/submissions/9920c3be-28e0-43c5-a115-7428cefb29a7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_d5.hex_7f.Thm_Helfgott_sum_arcs_eq_integral_Farc_book_v2
import Theorems.hex_bd.hex_57.Thm_Helfgott_Farc_integral_le_book

open MeasureTheory Set Finset
open scoped BigOperators

open Helfgott

theorem solution {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    (∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q,
        ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b,
          ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      ≤ C * ∑' n, ‖a n‖ ^ 2 := by
  have hQ₀0 : (0 : ℝ) < (Q₀ : ℝ) := by linarith
  have hδ₀0 : (0 : ℝ) < δ₀ := by linarith
  have hx0 : (0 : ℝ) < x := by nlinarith [hx, hδ₀, hQ₀]
  have hsmall : δ₀ * (Q₀ : ℝ) ≤ x / 2 := by nlinarith [hx, hQ₀, hδ₀]
  have hv2 := Helfgott.sum_arcs_eq_integral_Farc_book_v2
    (δ₀ := δ₀) (R := (Q₀ : ℝ)) (x := x) hx0 hδ₀0 hQ₀0 hsmall hsummable
  have h1 : (∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q,
        ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b,
          ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      = ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x),
          Farc (fun n => ((a n) : ℂ)) δ₀ ((Q₀ : ℝ)) x β := by
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using hv2
  rw [h1]
  exact Helfgott.Farc_integral_le_book hprime hsummable hδ₀ hQ₀ hx hC
