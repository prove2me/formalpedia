-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_2_3_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:03:29.265259+00:00
-- url     : https://prove2.me/submissions/c1f01c7b-7117-4a39-831e-27dea4f65724

import Definitions.hex_8b.hex_e8.Def_RamanujanLostNotebook_PartI_ch02_ch02A1prime
import Definitions.hex_3b.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02ClassG__3b3349
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_9d.hex_97.Def_RNotes_P2M_PartI_theorem_2_3_2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_2_3_2_c`

Title: Degree-five class-invariant relation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.3.2, p. 70, eq. (2.3.34).
Follows from: `RNotes.PartI.Chapter02.RRClassInvariantCore.mod5_product_complex` (the generic degree-five product relation), transported to the class invariants by `theorem_2_3_2_aux.classInv_degree_five_data`.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) :
    let A1prime : ℝ := ch02A1prime ((n : ℝ));
    let V : ℝ := (ch02ClassG ((25 * (n : ℝ))) / ch02ClassG ((n : ℝ)));
    (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧
    (ch02ClassG ((n : ℝ))) ≠ 0 ∧
    (Real.sqrt (5)) ≠ 0 ∧
    (((A1prime ^ 2) * V)) ≠ 0 ∧
    ((V ^ 3)) ≠ 0 ∧
    ((((A1prime ^ 2) * V) / Real.sqrt (5)) - (Real.sqrt (5) / ((A1prime ^ 2) * V))) =
      (((V ^ 3) - (1 / (V ^ 3))) / Real.sqrt (5)) := by
  intro A1prime V
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨y, q, u, v, w, hy, hq, hq1, hyq, hu, hv, hw, hA, hA1, hV, hU, hG, hg, hF10, hF5,
    hm5, hm5n⟩ := classInv_degree_five_data (n : ℝ) hn'
  have hVe : V = y ^ 4 / v := hV
  have hAe : A1prime = y ^ 4 * (u * v) := hA1
  have hV0 : 0 < V := by rw [hVe]; positivity
  have hA0 : 0 < A1prime := by rw [hAe]; positivity
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs50 : 0 < Real.sqrt 5 := by positivity
  refine ⟨hF5.ne', hG.ne', hs50.ne', by positivity, by positivity, ?_⟩
  have hk : y ^ 24 * u ^ 4 * v ^ 4 - 5 * v ^ 2 - y ^ 24 * u ^ 2 + u ^ 2 * v ^ 6 = 0 := by
    linear_combination y ^ 24 * hm5 - (u ^ 2 * v ^ 6 - 5 * v ^ 2) * hyq
  have hW0 : 0 < A1prime ^ 2 * V := by positivity
  have key : (A1prime ^ 2 * V) ^ 2 * V ^ 3 - 5 * V ^ 3 = (A1prime ^ 2 * V) * (V ^ 6 - 1) := by
    rw [hVe, hAe]
    have e : ((y ^ 4 * (u * v)) ^ 2 * (y ^ 4 / v)) ^ 2 * (y ^ 4 / v) ^ 3 - 5 * (y ^ 4 / v) ^ 3 -
        ((y ^ 4 * (u * v)) ^ 2 * (y ^ 4 / v)) * ((y ^ 4 / v) ^ 6 - 1) =
        y ^ 12 / v ^ 5 * (y ^ 24 * u ^ 4 * v ^ 4 - 5 * v ^ 2 - y ^ 24 * u ^ 2 + u ^ 2 * v ^ 6) := by
      field_simp
      ring
    rw [hk, mul_zero] at e
    exact sub_eq_zero.mp e
  set W := A1prime ^ 2 * V
  have e : W / Real.sqrt 5 - Real.sqrt 5 / W - (V ^ 3 - 1 / V ^ 3) / Real.sqrt 5 =
      (W ^ 2 * V ^ 3 - Real.sqrt 5 ^ 2 * V ^ 3 - W * (V ^ 6 - 1)) / (Real.sqrt 5 * W * V ^ 3) := by
    field_simp
  rw [hs5, key, sub_self, zero_div] at e
  exact sub_eq_zero.mp e
