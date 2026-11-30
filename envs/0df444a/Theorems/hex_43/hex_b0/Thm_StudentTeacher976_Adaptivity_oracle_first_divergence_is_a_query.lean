-- Prove2me | Theorems.hex_43.hex_b0.Thm_StudentTeacher976_Adaptivity_oracle_first_divergence_is_a_query
-- name    : StudentTeacher976.Adaptivity.oracle_first_divergence_is_a_query
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:37:56.906683+00:00
-- url     : https://prove2.me/theorems/43b09f71-7316-598b-bb0c-536d4a687984
-- title:
--   The first divergent oracle transition answers a shared query differently
-- statement:
--   Fix a finite transition-table oracle machine $M$, Boolean oracles $O,J$, an input $x$, and a deadline $T$. If their configurations at $T$ differ, then there is a time $t<T$ such that both executions have identical configurations at every $s\le t$, while their next configurations differ. Their common configuration at $t$ is a query state. Writing $q_t$ for its query word,
--
--   $$J(q_t)\ne O(q_t),\qquad |q_t|\le t.$$
--
--   Thus any divergence has a first shared query receiving different answers, whose word length is bounded by the preceding elapsed time. Neither execution is assumed to halt and neither oracle is required to be computable. The result supplies a precise operational witness to failure of an oracle substitution.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Section3.1 pp20–22, operational support for substituting oracle answers while running the fixed student. Published OTM.step query branch and initially empty query tape; first-divergence form of the oracle substitution argument in Gottesman, CMSC858L Spring2023 Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, Section9.4 p4.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.oracle_first_divergence_is_a_query (M : OTM) (O J : Oracle) (x : Word) (T : ℕ)
    (hne : M.runCfg J x T ≠ M.runCfg O x T) :
    ∃ t, t < T ∧
      (∀ s, s ≤ t → M.runCfg J x s = M.runCfg O x s) ∧
      (let c := M.runCfg O x t;
        c.state = 3 ∧
        J (OTM.readBits c.query c.qhi) ≠ O (OTM.readBits c.query c.qhi) ∧
        (OTM.readBits c.query c.qhi).length ≤ t ∧
        M.runCfg J x (t+1) ≠ M.runCfg O x (t+1)) := by sorry
