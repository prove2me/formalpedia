-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_2_3_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:03:26.386368+00:00
-- url     : https://prove2.me/submissions/f2634ec7-3010-470e-956f-e5ad6418b36e

import Definitions.hex_4c.hex_75.Def_RamanujanLostNotebook_PartI_ch02_ch02Aprime
import Definitions.hex_5f.hex_fe.Def_RamanujanLostNotebook_PartI_ch02_ch02Classg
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
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_2_3_2_b`

Title: Degree-five class-invariant relation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.3.2, p. 70, eq. (2.3.33).
Follows from: `RNotes.PartI.Chapter02.RRClassInvariantCore.mod5_product_complex` (the generic degree-five product relation), transported to the class invariants by `theorem_2_3_2_aux.classInv_degree_five_data`.
Difference: the definition `ch02Classg` is imported from the vendored module `Definitions.Def_RamanujanLostNotebook_PartI_ch02_ch02ClassgLower` (text identical to the platform definition); the platform module name `Definitions.Def_RamanujanLostNotebook_PartI_ch02_ch02Classg` differs from the one for `ch02ClassG` only in letter case.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) :
    let Aprime : ℝ := ch02Aprime ((n : ℝ));
    let U : ℝ := (ch02Classg ((25 * (n : ℝ))) / ch02Classg ((n : ℝ)));
    (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧
    (ch02Classg ((n : ℝ))) ≠ 0 ∧
    ((Real.sqrt (5) * U)) ≠ 0 ∧
    ((Aprime ^ 2)) ≠ 0 ∧
    ((U ^ 3)) ≠ 0 ∧
    (Real.sqrt (5)) ≠ 0 ∧
    (((Aprime ^ 2) / (Real.sqrt (5) * U)) + ((Real.sqrt (5) * U) / (Aprime ^ 2))) =
      (((U ^ 3) + (1 / (U ^ 3))) / Real.sqrt (5)) := by
  intro Aprime U
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨y, q, u, v, w, hy, hq, hq1, hyq, hu, hv, hw, hA, hA1, hV, hU, hG, hg, hF10, hF5,
    hm5, hm5n⟩ := classInv_degree_five_data (n : ℝ) hn'
  have hUe : U = y ^ 4 / w := hU
  have hAe : Aprime = y ^ 8 * u := hA
  have hU0 : 0 < U := by rw [hUe]; positivity
  have hA0 : 0 < Aprime := by rw [hAe]; positivity
  refine ⟨hF10.ne', hg.ne', by positivity, by positivity, by positivity, by positivity, ?_⟩
  apply classInv_plus_form _ _ (by positivity) hU0.ne'
  have hk : y ^ 24 * u ^ 4 * w ^ 4 + 5 * w ^ 2 - y ^ 24 * u ^ 2 - u ^ 2 * w ^ 6 = 0 := by
    linear_combination y ^ 24 * hm5n + (u ^ 2 * w ^ 6 - 5 * w ^ 2) * hyq
  rw [hUe, hAe]
  have e : ((y ^ 8 * u) ^ 2) ^ 2 * (y ^ 4 / w) ^ 2 + 5 * (y ^ 4 / w) ^ 4 -
      (y ^ 8 * u) ^ 2 * ((y ^ 4 / w) ^ 6 + 1) =
      y ^ 16 / w ^ 6 * (y ^ 24 * u ^ 4 * w ^ 4 + 5 * w ^ 2 - y ^ 24 * u ^ 2 - u ^ 2 * w ^ 6) := by
    field_simp
    ring
  rw [hk, mul_zero] at e
  exact sub_eq_zero.mp e
