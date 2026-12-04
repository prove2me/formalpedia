-- Prove2me | Theorems.hex_1c.hex_cd.Thm_PNPMission_xsat_distinct
-- name    : PNPMission.xsat_distinct
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:21.9821+00:00
-- url     : https://prove2.me/theorems/1ccd8ea5-9f9d-5a6c-9a7b-8dd68647b56c
-- title:
--   Distinct variables of the 3SAT image Λ(Θ)
-- statement:
--   Let $\Theta$ be a MAX-XOROR instance with clauses $D_1,\dots,D_m$, and let $\Lambda(\Theta)$ be obtained by replacing each clause $D=x\vee(y\oplus z)$ with the two 3SAT clauses $x\vee y\vee z$ and $x\vee\bar y\vee\bar z$ on the same variables. If every clause of $\Theta$ is on three distinct variables, so is every clause of $\Lambda(\Theta)$; thus $\Lambda(\Theta)$ is an instance of MAX-E3SAT.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L217, Section 6 (A Reduction from MAX-XOROR to MAX-E3SAT), distinct variables; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.xsat_distinct {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (hΨ : ∀ i, Distinct (Ψ i)) :
    ∀ i, ∀ cl ∈ xsatGadgetClauses (Ψ i), Distinct cl := by sorry
