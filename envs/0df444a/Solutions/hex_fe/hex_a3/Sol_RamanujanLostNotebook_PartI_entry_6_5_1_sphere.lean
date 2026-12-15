-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_5_1_sphere
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:50:16.091598+00:00
-- url     : https://prove2.me/submissions/6246c11e-6b8c-4b2e-9a05-e9bc764b296e

import Definitions.hex_40.hex_54.Def_RamanujanLostNotebook_PartI_ch06_ch6SphereConvergent
import Definitions.hex_3d.hex_36.Def_RNotes_P2M_PartI_entry_6_5_1_sphere_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_5_1_sphere`

Title: Bauer–Muir transformation with nonnegative k, convergence on the Riemann sphere.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.5.1, p. 162, eq. (6.5.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℝ) (hk : 0 ≤ k) (q : ℂ) (hq : ‖q‖ < 1) (hre : 0 < q.re) :
    let al : ℂ := ((1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ)
    let be : ℂ := ((-1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ)
    ∃ w : OnePoint ℂ,
      Filter.Tendsto (ch6SphereConvergent (fun n => (k : ℂ) + q ^ n) (fun _ => 1))
        Filter.atTop (nhds w) ∧
      Filter.Tendsto (ch6SphereConvergent (fun n => q ^ n)
        (fun n => if n = 0 then al else al + be * q ^ n)) Filter.atTop (nhds w) := by
  intro al be
  have hsq : Real.sqrt (1 + 4 * k) ^ 2 = 1 + 4 * k := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt (1 + 4 * k) := by
    have hs0 := Real.sqrt_nonneg (1 + 4 * k)
    nlinarith
  have hα : 1 ≤ (1 + Real.sqrt (1 + 4 * k)) / 2 := by linarith
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  obtain ⟨w, h1, h2⟩ := e651_sphere ((1 + Real.sqrt (1 + 4 * k)) / 2) hα q hq hq0
  have hkr : ((1 + Real.sqrt (1 + 4 * k)) / 2) ^ 2 - (1 + Real.sqrt (1 + 4 * k)) / 2 = k := by
    linear_combination hsq / 4
  have hk : (((1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ) : ℂ) ^ 2 -
      (((1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ) : ℂ) = (k : ℂ) := by
    exact_mod_cast hkr
  have hbe : (((1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ) : ℂ) - 1 = be := by
    show (((1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ) : ℂ) - 1 = (((-1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ) : ℂ)
    push_cast
    ring
  refine ⟨w, ?_, ?_⟩
  · rw [hk] at h1
    exact h1
  · rw [hbe] at h2
    exact h2
