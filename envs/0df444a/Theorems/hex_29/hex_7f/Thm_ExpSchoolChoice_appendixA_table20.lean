-- Prove2me | Theorems.hex_29.hex_7f.Thm_ExpSchoolChoice_appendixA_table20
-- name    : ExpSchoolChoice.appendixA_table20
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:32.715261+00:00
-- url     : https://prove2.me/theorems/297f79b7-eb24-58e6-b814-cdf0db11a979
-- title:
--   Appendix A, Table 20 — DA, EADA and RM on the experimental market
-- statement:
--   For the experimental market (18 students, 7 schools, capacities $4,4,2,2,2,2,2$, true preferences of Table 18, priorities of Table 19): DA outputs $\mu^{DA}$, the simplified all-consent EADA outputs $\mu^{EADA}$, and $\mu^{RM}$ is a rank-minimizing matching, with the three matchings as listed in Appendix A; and Table 20 holds:
--
--   | | PE? | JE? | #JE triples | #JE students | rank profile $\rho$ | avg rank $\bar r$ |
--   |---|---|---|---|---|---|---|
--   | DA | No | No | 0 | 0 | (6,4,4,1,1,0,2) | 49/18 |
--   | EADA | Yes | Yes | 3 | 2 | (7,5,3,1,0,0,2) | 44/18 |
--   | RM | Yes | Yes | 30 | 8 | (9,7,1,1,0,0,0) | 30/18 |
--
--   "JE? No" means stable (no blocking pair) and "JE? Yes" means not stable; JE triples are $(i,s,j)$ with $s\succ_i\mu(i)$, $\mu(j)=s$, $i\lhd_s j$, and JE students are their first coordinates.
--
--   Differences from the source:
--   - encoding: students i_1…i_n and schools s_1…s_m → Fin n and Fin m with i_k ↦ k−1, s_k ↦ k−1; reason: Lean convention; a relabelling, same instance
--   - reading: μ^RM is the matching of 'our mechanism' RM → μ^RM ∈ rmSet: μ^RM minimizes total rank over all matchings; reason: RM selects one of several (95) minimizers at random (footnote 6), so the outcome claim is membership
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Appendix A, Table 20, pp. 43–44

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model
import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances

namespace ExpSchoolChoice

open SchoolChoice.TTC

/-- **Appendix A, Table 20** (Freer, Klein and Ortega, Experimental School Choice with Parents,
arXiv:2603.24615v1, Appendix A, pp. 43–44). For the experimental market (18 students, 7 schools,
capacities `4, 4, 2, 2, 2, 2, 2`, true preferences of Table 18, priorities of Table 19):
* DA outputs `μ^DA`, simplified all-consent EADA outputs `μ^EADA`, and `μ^RM` is a
  rank-minimizing matching (an RM outcome), with `μ^DA, μ^EADA, μ^RM` as listed in Appendix A;
* DA row: `μ^DA` is not Pareto-efficient, has no justified envy (it is stable), `0` JE triples,
  `0` JE students, rank profile `(6, 4, 4, 1, 1, 0, 2)`, average rank `49/18`;
* EADA row: `μ^EADA` is Pareto-efficient, has justified envy, `3` JE triples, `2` JE students,
  rank profile `(7, 5, 3, 1, 0, 0, 2)`, average rank `44/18`;
* RM row: `μ^RM` is Pareto-efficient, has justified envy, `30` JE triples, `8` JE students,
  rank profile `(9, 7, 1, 1, 0, 0, 0)`, average rank `30/18`.

**Formalization Note.** `i_k ↦ k − 1`, `s_k ↦ k − 1`. "JE? No" is stability (no blocking pair,
Section 3) and "JE? Yes" its negation. JE triples and JE students are as in the Table 20 caption
(`jeTriples`, `jeStudents`). The rank profile is the list `[ρ_1, …, ρ_7]` with paper (1-based)
ranks; the average rank is in `ℚ`. RM is set-valued: `μ^RM ∈ rmSet` says that `μ^RM` minimizes
total rank over all matchings (there are other minimizers). -/
theorem appendixA_table20 :
    da marketCap marketPref marketPri = (fun i => some (marketMuDA i)) ∧
    eada marketCap marketPref marketPri = (fun i => some (marketMuEADA i)) ∧
    marketMuRM ∈ rmSet marketCap marketPref ∧
    -- DA row
    IsMatching marketCap marketMuDA ∧
    ¬ IsParetoEfficient marketCap marketPref marketMuDA ∧
    IsStable marketCap marketPref marketPri marketMuDA ∧
    (jeTriples marketPref marketPri marketMuDA).card = 0 ∧
    (jeStudents marketPref marketPri marketMuDA).card = 0 ∧
    rankProfile marketPref marketMuDA = [6, 4, 4, 1, 1, 0, 2] ∧
    averageRank marketPref marketMuDA = 49 / 18 ∧
    -- EADA row
    IsMatching marketCap marketMuEADA ∧
    IsParetoEfficient marketCap marketPref marketMuEADA ∧
    ¬ IsStable marketCap marketPref marketPri marketMuEADA ∧
    (jeTriples marketPref marketPri marketMuEADA).card = 3 ∧
    (jeStudents marketPref marketPri marketMuEADA).card = 2 ∧
    rankProfile marketPref marketMuEADA = [7, 5, 3, 1, 0, 0, 2] ∧
    averageRank marketPref marketMuEADA = 44 / 18 ∧
    -- RM row
    IsParetoEfficient marketCap marketPref marketMuRM ∧
    ¬ IsStable marketCap marketPref marketPri marketMuRM ∧
    (jeTriples marketPref marketPri marketMuRM).card = 30 ∧
    (jeStudents marketPref marketPri marketMuRM).card = 8 ∧
    rankProfile marketPref marketMuRM = [9, 7, 1, 1, 0, 0, 0] ∧
    averageRank marketPref marketMuRM = 30 / 18 := by sorry

end ExpSchoolChoice
