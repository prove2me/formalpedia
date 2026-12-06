-- Prove2me | Theorems.hex_2c.hex_17.Thm_RamanujanLostNotebook_PartI_entry_3_2_10_c_u
-- name    : RamanujanLostNotebook.PartI.entry_3_2_10_c_u
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:19:20.47854+00:00
-- url     : https://prove2.me/theorems/2c17bc7a-fefe-4d99-ba9a-a7b1e2a243b0
-- title:
--   Common rational parameter c_u
-- statement:
--   ch03RRF(q) is the limit of the finite convergents of 1/(1+q/(1+q²/(1+…))); ch03RRReal(q)=q^(1/5)ch03RRF(q) on the positive-real branch. For parameters (q : ℝ) (hq : 0 < q) (hq1 : q < 1). Let u=ch03RRReal q ^ 5, v=ch03RRReal (q ^ 2) ^ 5, t=ch03RRReal q * ch03RRReal (q ^ 2) ^ 2. Then u = t * ((1 - t) / (1 + t)) ^ 2. The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: The source leaves the real domain implicit; we state 0 < q < 1 and use positive real radicals. This interpretation follows the positive-variable arguments on pp. 90–91; no complex radical identity is claimed. The printed t is unspecified apart from its upper bound. We identify the common parameter as t=R(q)R(q^2)^2, retain its bound, and split the two formulas with this identical t; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: The source leaves the real domain implicit; we state 0 < q < 1 and use positive real radicals. This interpretation follows the positive-variable arguments on pp. 90–91; no complex radical identity is claimed. The printed t is unspecified apart from its upper bound. We identify the common parameter as t=R(q)R(q^2)^2, retain its bound, and split the two formulas with this identical t; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.10, p. 92.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_10_c_u (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
  let u : ℝ := ch03RRReal q ^ 5
  let v : ℝ := ch03RRReal (q ^ 2) ^ 5
  let t : ℝ := ch03RRReal q * ch03RRReal (q ^ 2) ^ 2
  (0 < t) ∧
  (t ≤ Real.sqrt 5 - 2) ∧
  (ch03RRConverges (q : ℂ)) ∧
  (ch03RRConverges ((q ^ 2) : ℂ)) ∧
  ((1 + t) ≠ 0) ∧
  (u = t * ((1 - t) / (1 + t)) ^ 2) := by sorry
end RamanujanLostNotebook.PartI
