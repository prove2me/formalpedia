-- Prove2me | Theorems.hex_34.hex_63.Thm_CityPSS_coron_optimal
-- name    : CityPSS.coron_optimal
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.157008+00:00
-- url     : https://prove2.me/theorems/34633028-34b2-598f-ba1c-f7134986aa69
-- title:
--   No simple reduction for FDH loses less than a factor about $q_S$
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$, $q\in\mathbb N$ and $m_0,\dots,m_q$ messages. A simple reduction $R$ from inverting $f$ to forging FDH initializes a state from its coins and the instance $y$, answers each hash or signing query of one forger from that state, and maps the forger's output to a candidate preimage; it runs the forger once and never rewinds it. For every such $R$,
--   $$\Pr_{\omega,i,x}\big[R^{\mathcal F}(f(x))=x\big]\le\mathrm{Adv}^{\mathrm{ow}}_f(\mathrm{metaRed}(f,q,(m_j),R))+\frac1{q+1},$$
--   where $\mathcal F$ is Coron's ideal forger (`ideal_wins`) and $\mathrm{metaRed}$ is the fixed meta-reduction of the definition file, which rewinds $R$ to obtain a signature on $m_i$ from another signing phase and uses $f$ only in the forward direction.
-- source:
--   J.-S. Coron, Optimal security proofs for PSS and other signature schemes, EUROCRYPT 2002, https://eprint.iacr.org/2001/062, Section 5 (optimality of FDH's reduction for schemes with unique signatures); this is the single-run ($r=1$), forger-success-1 special case

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **No simple reduction for FDH loses less than a factor `qS + 1` (Cor02, Section 5;
the single-run, success-probability-1 special case of Coron's theorem).**
For every simple (straight-line, non-rewinding) black-box reduction `R` and every list of
messages, the success probability of `R` run with Coron's ideal forger (`q` signing
queries, success probability `1` by `ideal_wins`) exceeds the one-wayness advantage of the
fixed meta-reduction `metaRed f q msgs R`, which uses `f` only in the forward direction,
by at most `1 / (q + 1)`. -/
theorem coron_optimal {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type}
    [Fintype M] [DecidableEq M] (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M)
    (R : SimpleRed G M) :
    succRed f R (idealForger f q msgs) ≤ advOW f (metaRed f q msgs R) + 1 / (q + 1) := by
  sorry

end CityPSS
