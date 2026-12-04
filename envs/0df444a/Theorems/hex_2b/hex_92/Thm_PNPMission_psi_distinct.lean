-- Prove2me | Theorems.hex_2b.hex_92.Thm_PNPMission_psi_distinct
-- name    : PNPMission.psi_distinct
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.020156+00:00
-- url     : https://prove2.me/theorems/2b92fa75-3f97-5942-858b-e61ad2e6ce62
-- title:
--   Distinct variables of the 3SAT image Ψ(Φ)
-- statement:
--   Let $\Phi$ be a 3SAT instance with $m$ clauses, each on three distinct variables, and let $\Psi(\Phi)$ be obtained by replacing clause $C_i=x\vee y\vee z$ with the three clauses $x\vee(\bar y\oplus a_i)$, $y\vee(a_i\oplus b_i)$, $z\vee(\bar y\oplus b_i)$, where $a_i,b_i$ are literals (of arbitrary signs) of two fresh variables private to clause $i$. Then every clause of $\Psi(\Phi)$ is on three distinct variables.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L193, Proposition 8 (Distinct Variables of Ψ(Φ)); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.psi_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ psiBlock Φ sg i, Distinct cl := by sorry
