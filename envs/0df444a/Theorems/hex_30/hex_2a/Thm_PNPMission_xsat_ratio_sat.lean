-- Prove2me | Theorems.hex_30.hex_2a.Thm_PNPMission_xsat_ratio_sat
-- name    : PNPMission.xsat_ratio_sat
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.213404+00:00
-- url     : https://prove2.me/theorems/302a3fdc-8822-5da8-816c-0628ba233248
-- title:
--   Ratio transfer from MAX-E3SAT to satisfiable MAX-XOROR: ρ gives 2ρ − 1
-- statement:
--   Let $\Theta$ be a MAX-XOROR instance with $m$ clauses and $\rho$ a rational. If an assignment $\sigma$ satisfies at least $\rho\cdot 2m$ clauses of $\Lambda(\Theta)$, then it satisfies at least $(2\rho-1)m$ clauses of $\Theta$. When $\Theta$ is satisfiable, $2m=\mathrm{OPT}_\vee(\Lambda(\Theta))$ and $m=\mathrm{OPT}(\Theta)$, so a ratio $\rho$ for MAX-E3SAT on $\Lambda(\Theta)$ gives the ratio $2\rho-1$ for $\Theta$; for $\rho=7/8$ this is $3/4$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L257, Proposition 13 (Transfer of Approximation Ratios); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.xsat_ratio_sat {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((2 * m : ℕ) : ℚ) ≤ (xsatVal Ψ σ : ℚ)) :
    (2 * ρ - 1) * (m : ℚ) ≤ (xorVal Ψ σ : ℚ) := by sorry
