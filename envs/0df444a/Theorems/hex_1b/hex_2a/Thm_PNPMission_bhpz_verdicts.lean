-- Prove2me | Theorems.hex_1b.hex_2a.Thm_PNPMission_bhpz_verdicts
-- name    : PNPMission.bhpz_verdicts
-- status  : Open
-- author  : @Frank Vega
-- created : 2026-12-03T00:39:43.309727+00:00
-- url     : https://prove2.me/theorems/1b2acb03-8e71-54af-a45c-7ad4b5a7e072
-- title:
--   BHPZ ratio $0.908$ for MAX NAE-3SAT, with one verdict per clause
-- statement:
--   There are a rational $\rho\ge 0.908$ and a polynomial-time computable map $A$ on bit strings such that for every MAX NAE-3SAT instance $\Phi$ with $m$ clauses, each on three distinct variables, there is an assignment $\sigma$ with
--
--   - $A$ maps the encoding of $\Phi$ to the list of $m$ bits whose $i$-th entry is `true` exactly when clause $i$ is not-all-equal satisfied by $\sigma$;
--   - $$\mathrm{val}(\Phi,\sigma)\ \ge\ \rho\cdot \mathrm{OPT}(\Phi).$$
--
--   This is the approximation algorithm of Brakensiek, Huang, Potechin and Zwick (ratio about $0.9089$), stated with an output of one verdict per clause, so its length does not depend on the size of the variable names. It is used in place of `PNPMission.bhpz_algorithm`, whose output is an assignment.
-- source:
--   Brakensiek, Huang, Potechin, Zwick, On the mysteries of MAX NAE-SAT, SIAM J. Discrete Math. 39(1), 267–313, 2025, https://doi.org/10.1137/23M1591578

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.bhpz_verdicts :
    ∃ (ρ : ℚ) (A : List Bool → List Bool), 908 / 1000 ≤ ρ ∧ PolyTimeComputable A ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ), (∀ i, Distinct (Φ i)) →
        ∃ σ : ℕ → Bool,
          A (instanceBits (List.ofFn Φ)) = List.ofFn (fun i => decide (naeClause σ (Φ i) = 1)) ∧
          ∀ o : ℕ, NaeOpt Φ o → ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ) := by sorry
