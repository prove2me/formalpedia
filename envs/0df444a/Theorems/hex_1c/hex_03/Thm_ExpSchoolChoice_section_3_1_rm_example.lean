-- Prove2me | Theorems.hex_1c.hex_03.Thm_ExpSchoolChoice_section_3_1_rm_example
-- name    : ExpSchoolChoice.section_3_1_rm_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:26.573857+00:00
-- url     : https://prove2.me/theorems/1c03b2d6-d433-5c08-9a8e-61fafaed01e1
-- title:
--   Section 3.1, RM example (Table 2) — a rank-minimizing matching
-- statement:
--   For the problem of Table 2: $\mu^{EADA}$ has total rank $9$ and some matching has strictly smaller total rank; $\mu^{RM}=(i_1\text{–}s_1,i_2\text{–}s_2,i_3\text{–}s_4,i_4\text{–}s_3)$ is a rank-minimizing matching (total rank $7$, minimal over all matchings); the ranks of $i_1,\dots,i_4$ under $\mu^{RM}$ are $(3,1,1,2)$.
--
--   Differences from the source:
--   - reading: rank profile (3, 1, 1, 2) → the student-by-student rank vector (rk_i1(μ(i1)), …, rk_i4(μ(i4))) = (3, 1, 1, 2); reason: in Section 3.1 the listed numbers are the four students' ranks (the Table 20 histogram of (3,1,1,2) would be (2,1,1,0))
--   - encoding: students i_1…i_n and schools s_1…s_m → Fin n and Fin m with i_k ↦ k−1, s_k ↦ k−1; reason: Lean convention; a relabelling, same instance
--   - reading: a rank-minimizing matching ... is μ^RM → μ^RM ∈ rmSet (μ^RM is one of the matchings minimizing total rank); reason: RM picks one minimizer at random (footnote 6); Table 2 has two minimizers, so the page's 'a' is membership
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Section 3.1, p. 12

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances

namespace ExpSchoolChoice

open SchoolChoice.TTC

/-- **Section 3.1, RM example (Table 2)** (Freer, Klein and Ortega, Experimental School Choice
with Parents, arXiv:2603.24615v1, Section 3.1, p. 12). For the problem of Table 2: the total
rank of `μ^EADA` (which is `9`) can be reduced further by some matching;
`μ^RM = (i1–s1, i2–s2, i3–s4, i4–s3)` is a rank-minimizing matching (total rank `7`, minimal over
all matchings); and the students' ranks under `μ^RM` are `(3, 1, 1, 2)`.

**Formalization Note.** `i_k ↦ k − 1`, `s_k ↦ k − 1`. "Rank-minimizing matching" is membership in
`rmSet`, the set of matchings minimizing total rank (RM picks one at random; Table 2 has two
minimizers, so `μ^RM` is "a" rank-minimizing matching, as printed). "Rank profile `(3, 1, 1, 2)`"
is the student-by-student rank vector. -/
theorem section_3_1_rm_example :
    totalRank t2Pref t2MuEADA = 9 ∧
    (∃ ν : Fin 4 → Fin 4, IsMatching t2Cap ν ∧ totalRank t2Pref ν < totalRank t2Pref t2MuEADA) ∧
    t2MuRM ∈ rmSet t2Cap t2Pref ∧
    totalRank t2Pref t2MuRM = 7 ∧
    (fun i => rk (t2Pref i) (t2MuRM i)) = ![3, 1, 1, 2] := by sorry

end ExpSchoolChoice
