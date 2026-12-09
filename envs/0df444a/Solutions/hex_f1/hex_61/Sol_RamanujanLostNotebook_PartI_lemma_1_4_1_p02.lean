-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_1_4_1_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T00:12:57.123361+00:00
-- url     : https://prove2.me/submissions/5326f1b3-5bf3-41c6-bde7-c9afeaa9aa48

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_3f.hex_3b.Def_RNotes_P2M_PartI_entry_1_4_1_aux2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

open Filter
open RNotes hiding ramanujanTheta
open scoped Topology

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_4_1_p02`

Title: Golden-ratio theta dissection, beta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.4.1, p. 22, eq. (1.4.6).
Follows from: the beta theta dissection `theta_dissection_beta` and its product
evaluation `theta_dissection_beta_prod` in `entry_1_4_1_aux2.lean`.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) :
    ((ramanujanTheta ((-((Complex.exp (t)) ^ 2))) ((-((Complex.exp (t)) ^ 3)))) - (((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp ((t / 5)))) * (ramanujanTheta ((-(Complex.exp (t)))) ((-((Complex.exp (t)) ^ 4)))))) = ((ramanujanTheta ((-(Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))))) (((-((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))) ^ 4)) * (Complex.exp ((t / 5)))))) / (1 - (Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))))) := by
  have hbridge : RamanujanLostNotebook.PartI.ramanujanTheta = RNotes.ramanujanTheta := rfl
  rw [hbridge]
  have hβ : (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) = beta := rfl
  have hζ : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5) = zeta := rfl
  rw [hβ, hζ]
  have hx : ‖Complex.exp (t/5)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp
    linarith
  have hx0 : Complex.exp (t/5) ≠ 0 := Complex.exp_ne_zero _
  have hdisc := theta_dissection_beta t ht
  have hprod := theta_dissection_beta_prod (Complex.exp (t/5)) hx hx0
  have hne : (1 - zeta) ≠ 0 := by
    rw [sub_ne_zero]
    exact (zeta_primitive.ne_one (by norm_num)).symm
  rw [hdisc, hprod, mul_div_cancel_left₀ _ hne]
