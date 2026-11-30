-- Prove2me | Theorems.hex_0d.hex_6e.Thm_StudentTeacher976_Adaptivity_delta_boolean_closure
-- name    : StudentTeacher976.Adaptivity.delta_boolean_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:50:38.63026+00:00
-- url     : https://prove2.me/theorems/0d6e121f-827f-5949-a650-6793757214c1
-- title:
--   Deterministic oracle language classes are closed under Boolean operations
-- statement:
--   For every hierarchy level $i$, deterministic polynomial-time oracle languages are closed under complement, intersection and union. If $L,K\in\Delta_{i+1}^p$, then
--
--   $$L^{\mathrm c}\in\Delta_{i+1}^p,\qquad L\cap K\in\Delta_{i+1}^p,\qquad L\cup K\in\Delta_{i+1}^p.$$
--
--   Every resulting language has an actual finite oracle decider with one fixed hierarchy oracle and a global polynomial clock on every word. The original languages may use different fixed oracles within the same hierarchy level; the uniform pairing construction handles their combination. This concerns the deterministic oracle class and makes no complement-closure assertion about $\Sigma_i^p$.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 deterministic oracle conventions, Definition1.1 p6 verifier predicates, Section3.1 p19 the implication verifier phi-prime. Standard operational Boolean closure supporting verifier composition and exact encoding guards.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.delta_boolean_closure (i : ℕ) (L K : Language) (hL : L∈Delta i) (hK : K∈Delta i) :
    Lᶜ∈Delta i ∧ (L∩K)∈Delta i ∧ (L∪K)∈Delta i := by sorry
