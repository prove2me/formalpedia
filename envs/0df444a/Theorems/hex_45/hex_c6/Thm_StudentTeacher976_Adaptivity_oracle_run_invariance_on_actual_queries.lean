-- Prove2me | Theorems.hex_45.hex_c6.Thm_StudentTeacher976_Adaptivity_oracle_run_invariance_on_actual_queries
-- name    : StudentTeacher976.Adaptivity.oracle_run_invariance_on_actual_queries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:34:18.034524+00:00
-- url     : https://prove2.me/theorems/45c68770-c529-5578-aefc-63fd24a2a35c
-- title:
--   Actual-query agreement preserves the entire oracle run
-- statement:
--   Let $M$ be the published finite transition-table oracle machine, $O,J$ arbitrary Boolean oracles, $x$ a binary input, and $T$ a deadline. Suppose $J$ gives the same answer as $O$ on every query actually issued by the reference execution $M^O(x)$ before $T$. Then, simultaneously for every $t\le T$,
--
--   $$\operatorname{cfg}(M^J,x,t)=\operatorname{cfg}(M^O,x,t).$$
--
--   Consequently the optional halting result, work-tape output word and recorded visited space are identical at each such time. The hypothesis concerns only query-state configurations on the reference path; it requires neither agreement on every short word nor an additional query-coverage premise for the substituted execution. No halting or oracle complexity assumption is imposed.
--
--   This operational locality principle supports simulation by a supplied query-answer function and length-uniform advice.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Section3.1 pp20–22 (using the oracle student in the advice decision algorithm). Supporting operational equation for the published finite transition-table oracle machine: only the query-state branch of OTM.step depends on the oracle. See also Gottesman, CMSC858L Spring2023 Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, Section9.4 p4, substitution of oracle computations preserving behavior.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.oracle_run_invariance_on_actual_queries (M : OTM) (O J : Oracle) (x : Word) (T : ℕ)
    (hqueries : ∀ t, t < T →
      let c := M.runCfg O x t;
      c.state = 3 → J (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi)) :
    ∀ t, t ≤ T →
      M.runCfg J x t = M.runCfg O x t ∧
      M.result J x t = M.result O x t ∧
      M.output J x t = M.output O x t ∧
      M.space J x t = M.space O x t := by sorry
