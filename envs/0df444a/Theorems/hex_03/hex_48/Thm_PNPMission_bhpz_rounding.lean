-- Prove2me | Theorems.hex_03.hex_48.Thm_PNPMission_bhpz_rounding
-- name    : PNPMission.bhpz_rounding
-- status  : Open
-- author  : @Frank Vega
-- created : 2026-12-03T00:39:55.218157+00:00
-- url     : https://prove2.me/theorems/034899b9-274d-5c55-b7c9-c7ca535cfd74
-- title:
--   Deterministic BHPZ rounding of the basic SDP relaxation of MAX NAE-3SAT with ratio $0.9086$
-- statement:
--   There is a polynomial-time computable map $R$ on bit strings with the following property. For every MAX NAE-3SAT instance $\Psi$ with $m$ clauses, each on three distinct variables, and every rational matrix $X$ feasible for the basic semidefinite relaxation of $\Psi$ (definition `PNPMission_BHPZRelaxation`), there is an assignment $\sigma$ such that
--
--   - $R$ maps the pair (encoding of $\Psi$, encoding of $X$) to the list of values $\sigma(v)$ of the variables $v$ at the $3m$ literal occurrences, in clause order;
--   - $$\mathrm{val}(\Psi,\sigma)\ \ge\ 0.9086\cdot \mathrm{sdp}(X,\Psi).$$
--
--   Brakensiek, Huang, Potechin and Zwick give a randomized rounding of this relaxation whose expected value is at least about $0.9089$ times the relaxed value on every clause with distinct variables. The value given to an occurrence depends only on its vector, and occurrences of the same variable carry the same vector, so the values are those of an assignment. This deterministic form, with ratio $0.9086$, is a formulation for this mission (derandomization with a small loss), stated as an open problem in its own right.
-- source:
--   Brakensiek, Huang, Potechin, Zwick, On the mysteries of MAX NAE-SAT, SIAM J. Discrete Math. 39(1), 267–313, 2025, https://doi.org/10.1137/23M1591578 (rounding with ratio ≈ 0.9089 for MAX NAE-3SAT)

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink

theorem PNPMission.bhpz_rounding :
    ∃ R : List Bool → List Bool, PolyTimeComputable R ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∀ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ, Feasible X Ψ →
          ∃ σ : ℕ → Bool,
            R (pairBits (instanceBits (List.ofFn Ψ)) (matBits X)) = (occVars Ψ).map σ ∧
              (9086 / 10000 : ℚ) * sdpVal X Ψ ≤ (naeVal Ψ σ : ℚ) := by sorry
