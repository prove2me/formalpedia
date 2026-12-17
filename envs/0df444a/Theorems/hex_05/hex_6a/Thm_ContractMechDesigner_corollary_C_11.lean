-- Prove2me | Theorems.hex_05.hex_6a.Thm_ContractMechDesigner_corollary_C_11
-- name    : ContractMechDesigner.corollary_C_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:33.170517+00:00
-- url     : https://prove2.me/theorems/056aa455-7c58-5b9d-88ff-ed021d64349a
-- title:
--   Corollary C.11 (corrected: $\Pr[v\ge\theta]$ for $1-F(\theta)$) — MHR sells at the reserve with probability at least $\Pr[v\ge0]/e$
-- statement:
--   For a random variable $v$ whose law $F$ is MHR (and satisfies Assumption 2.3), $\Pr[v\ge\theta]\ge\frac1e\Pr[v\ge0]$, where $\theta$ is the monopoly reserve of $F$.
--
--   Differences from the source:
--   - correction: $1-F(\theta)\ge\frac1e\Pr[v\ge0]$ → $\Pr[v\ge\theta]\ge\frac1e\Pr[v\ge0]$; reason: for $F$ uniform on $[0,1)$ with weight $1/2$ plus an atom $1/2$ at $1$ (MHR, Assumption 2.3) the reserve is $\theta=1$ and $1-F(1)=0<1/e$ (`DISPROOF.md` §6); off a right-endpoint atom the two agree
--   - reading: any MHR $F$ → MHR $F$ satisfying the standing Assumption 2.3; reason: the corollary is applied to contracted contribution laws, which satisfy it (Lemma C.4); $\theta$ is defined under it
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Corollary C.11, p. 42 (PDF 43)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Corollary C.11, p. 42 (PDF 43) (corrected): for a random variable `v` with an MHR law `F`,
`Pr[v ≥ θ] ≥ Pr[v ≥ 0]/e`, where `θ` is the monopoly reserve of `F`.

**Formalization Note.** The page prints `1 − F(θ)`; it differs from `Pr[v ≥ θ]` only when `θ` is
the right-endpoint atom allowed by Assumption 2.3, where `1 − F(θ) = 0` and the printed claim fails
(see `DISPROOF.md`). `F` satisfies the standing Assumption 2.3 (the corollary is applied to
contracted contribution distributions). -/
theorem corollary_C_11 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    (hmhr : IsMHR μ) :
    survival μ 0 / Real.exp 1 ≤ survival μ (monopolyReserve μ) := by sorry

end ContractMechDesigner
