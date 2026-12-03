-- Prove2me | Theorems.hex_18.hex_5c.Thm_PNPMission_bhpz_sdp_solver
-- name    : PNPMission.bhpz_sdp_solver
-- status  : Open
-- author  : @Frank Vega
-- created : 2026-12-03T00:39:54.886491+00:00
-- url     : https://prove2.me/theorems/185c52bc-fa16-5605-a20b-aaac19b7f1c6
-- title:
--   Solving the basic SDP relaxation of MAX NAE-3SAT to within a factor $1-10^{-4}$
-- statement:
--   There is a polynomial-time computable map $S$ on bit strings with the following property. For every MAX NAE-3SAT instance $\Psi$ with $m$ clauses, each on three distinct variables, $S$ maps the encoding of $\Psi$ to the encoding of a rational $3m\times 3m$ matrix $X$ that is feasible for the basic semidefinite relaxation with one vector per literal occurrence (definition `PNPMission_BHPZRelaxation`), and whose relaxed value satisfies
--   $$\mathrm{sdp}(X,\Psi)\ \ge\ \Bigl(1-\tfrac{1}{10000}\Bigr)\,\mathrm{val}(\Psi,\sigma)\qquad\text{for every assignment }\sigma .$$
--
--   Here $\mathrm{val}(\Psi,\sigma)$ is the number of clauses of $\Psi$ that are not-all-equal satisfied by $\sigma$. Every assignment gives a feasible solution of value $\mathrm{val}(\Psi,\sigma)$, so the statement asks for a near-optimal feasible solution with an exact rational output.
--
--   This is a formulation, for this mission, of solving the relaxation by the ellipsoid method (Grötschel, Lovász and Schrijver). The classical guarantee is additive and up to an arbitrarily small infeasibility, so this exact-feasibility, multiplicative form is stated as an open problem in its own right.
-- source:
--   Grötschel, Lovász, Schrijver, Geometric Algorithms and Combinatorial Optimization, Springer 1988, Ch. 3 and 9 (ellipsoid method for semidefinite programs); Brakensiek, Huang, Potechin, Zwick, SIAM J. Discrete Math. 39(1), 2025, https://doi.org/10.1137/23M1591578 (the relaxation)

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink

theorem PNPMission.bhpz_sdp_solver :
    ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ (m : ℕ) (Ψ : Fin m → Clause ℕ), (∀ i, Distinct (Ψ i)) →
        ∃ X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ,
          S (instanceBits (List.ofFn Ψ)) = matBits X ∧ Feasible X Ψ ∧
            ∀ σ : ℕ → Bool, (9999 / 10000 : ℚ) * (naeVal Ψ σ : ℚ) ≤ sdpVal X Ψ := by sorry
