-- Prove2me | Theorems.hex_30.hex_11.Thm_MmsApsXos_theorem_F_2_v2
-- name    : MmsApsXos.theorem_F_2_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T19:19:27.259738+00:00
-- url     : https://prove2.me/theorems/301144ee-8eda-5e7d-a48f-f8b527598b80
-- title:
--   Sufficient condition (10) for γ_n^{n0}(β,ε) ≥ ρ, α ≥ 3/11 (corrected: 3α+ε ≤ β ≤ 1 and ρ ≤ 3α+ε)
-- statement:
--   Let $\varepsilon>0$, $3/11\le\alpha<1/3$, $\alpha+\varepsilon\le\rho<1$ with $\rho\le3\alpha+\varepsilon$, $3\alpha+\varepsilon\le\beta\le1$ (hence $\beta>\alpha+\varepsilon$), and integers $1\le d\le n$, $n_0\ge1$. If condition (10) of p. 69 holds,
--   $$\tfrac{3(3\alpha-\rho-\alpha\ln(3\alpha)+\alpha\ln\rho)}{4\alpha}+\tfrac{1-3\alpha+(12\alpha-3)\ln(3\alpha)}{2(1-3\alpha)}\ge\tfrac{n_0}n+\varepsilon\bigl(\tfrac1\alpha+\tfrac{1-\ln(3\alpha)}{2(1-3\alpha)}\bigr)+\tfrac{1-\beta+(12\alpha-3)\ln\beta}{2(1-3\alpha)}+\tfrac{d(1-\rho/\beta)}n+\tfrac{3((3\alpha+\varepsilon)/\beta-\rho/\beta+1/d)}{2(\rho/\beta)(\rho d/\beta+1)}+\tfrac{3(1-(3\alpha+\varepsilon)/\beta)}{2((3\alpha+\varepsilon)/\beta)((3\alpha+\varepsilon)d/\beta+1)}+\tfrac{3\beta(\beta/d+4\alpha)}{4(3\alpha+\varepsilon)\alpha d}+\tfrac{\beta-\varepsilon-12\alpha+3}{2d(1-3\alpha)},$$
--   then the process of Definition F.1 satisfies $\gamma^{n_0}_n(\beta,\varepsilon)\ge\rho$.
--
--   Differences from the source:
--   - correction: β > α + ε (Definition F.1), no relation between β and 3α + ε → β ≥ 3α + ε in place of β > α + ε (which it implies); reason: false as printed: α = 3/10, ε = 1/50, β = 9/20, ρ = 449/1000, n = 1000, n0 = 2, d = 100 satisfy (10) (slack ≈ 0.238) while γ^2 = (1 − 4α/(3(β−ε−α)n))β ≈ 0.44862 < ρ; the proof splits the sum at ⌈(3α+ε)d/β⌉ ≤ d (p. 69), i.e. presupposes 3α + ε ≤ β, and Corollary F.1 uses β = 1 − δ; excluded: starts β < 3α + ε
--   - reading: 0 < δ ≤ 1 − (α + ε) (δ does not occur in (10)) → δ dropped; reason: a hypothesis on a variable the statement never uses
--   - encoding: integer d ≤ n; iteration n0 → 1 ≤ d ≤ n and n0 ≥ 1; reason: (10) divides by d; iterations are numbered from 1
--   - reading: α unrestricted in the statement → 3/11 ≤ α < 1/3; reason: the process γ_n^k(β, ε) of the statement is Definition F.1 (p. 68), which assumes 3/11 ≤ α < 1/3
--   - correction: α + ε ≤ ρ < 1 and no upper bound on β → in addition ρ ≤ 3α + ε and β ≤ 1; reason: this is a correction of the printed statement, whose parameter range is too wide. (a) The left side of (10) measures the descent from 1 through the branch point 3α down to ρ, and the proof splits the sum at ⌈(3α+ε)d/β⌉ with ρ below it (p. 69); for ρ above the branch point (10) can hold while the conclusion fails: α = 3/10, ε = 10⁻⁵, ρ = β = 999/1000, n = d = 10⁵, n0 = 2 (the second iterate is already below β = ρ). (b) The proof uses −ε ln β ≥ 0 (p. 72), i.e. β ≤ 1, which Definition C.3 of the same process states (1 ≥ β > α + ε, p. 50) and Definition F.1 omits; α = 33/100, ε = 1/2, ρ = 19/20, β = 8, n = 300, d = 150 satisfy (10) for all n0 ≤ 66146 while the process is below ρ from step 60961 on (numerical evaluation). The paper applies the theorem with β = 1 − δ and ρ below 3α, so its use is unaffected; excluded: targets ρ > 3α + ε and starts β > 1
--
--   **Formalization Note.** This statement supersedes `MmsApsXos.theorem_F_2`, which was disproved with a target $\rho=\beta$ above the branch point. The added hypotheses are `hρ3 : ρ ≤ 3α + ε` and `hβ1 : β ≤ 1`. The statement is open; it was checked numerically on random parameters (direct simulation of the recursion, and comparison of (10) with the exact continuous-time descent length), not proved.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem F.2, p. 69

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem F.2** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem F.2,
p. 69), corrected. For `ε > 0` let `α + ε ≤ ρ < 1` with **`ρ ≤ 3α + ε`**, consider `γ^k_n = γ^k_n(β, ε)`
(Definition F.1, `3/11 ≤ α < 1/3`) with **`3α + ε ≤ β ≤ 1`** (which gives the domain `β > α + ε`), and an integer
`1 ≤ d ≤ n`. Then `γ^{n0}_n ≥ ρ` if `n, n0, d` satisfy (10):
`3(3α − ρ − α ln(3α) + α ln ρ)/(4α) + (1 − 3α + (12α−3) ln(3α))/(2(1−3α)) ≥ n0/n
 + ε(1/α + (1 − ln(3α))/(2(1−3α))) + (1 − β + (12α−3) ln β)/(2(1−3α)) + d(1 − ρ/β)/n
 + 3((3α+ε)/β − ρ/β + 1/d)/(2(ρ/β)(ρd/β + 1)) + 3(1 − (3α+ε)/β)/(2((3α+ε)/β)((3α+ε)d/β + 1))
 + 3β(β/d + 4α)/(4(3α+ε)αd) + (β − ε − 12α + 3)/(2d(1−3α))`.

**Formalization Note.** The printed hypothesis `0 < δ ≤ 1 − (α+ε)` names a `δ` that does not
occur (the start is `β`) and is dropped; `d ≥ 1` because (10) divides by `d`; iterations count
from `n0 ≥ 1`. Correction: without `β ≥ 3α + ε` the claim is false — `α = 3/10`,
`ε = 1/50`, `β = 9/20`, `ρ = 449/1000`, `n = 1000`, `n0 = 2`, `d = 100` satisfy (10) while
`γ^2_n = (1 − 4α/(3(β−ε−α)n))β ≈ 0.44862 < ρ`. The proof splits the sum at `⌈(3α+ε)d/β⌉ ≤ d`, which
presupposes `3α + ε ≤ β` (p. 69); Corollary F.1 uses `β = 1 − δ`.

**Second correction** (this version). Two further conditions are needed: `ρ ≤ 3α + ε` and
`β ≤ 1`. (a) The left side of (10) is the continuous-time length of the descent from `1` through
the branch point `3α` down to `ρ`; for `ρ` above the branch point the first term is negative and
the formula no longer bounds the number of steps: `α = 3/10`, `ε = 10⁻⁵`, `ρ = β = 999/1000`,
`n = d = 10⁵`, `n0 = 2` satisfy (10) while `γ^2_n < β = ρ`. The proof splits the sum at
`⌈(3α+ε)d/β⌉` into the ranges `r ≥ ⌈ρd/β⌉` below and above it (p. 69), i.e. presupposes
`ρ ≤ 3α + ε`. (b) The proof bounds `−ε ln β ≥ 0` (p. 72), i.e. uses `β ≤ 1`, which is part of
Definition C.3 (`1 ≥ β > α + ε`, p. 50) of the same process but is not repeated in Definition
F.1: `α = 33/100`, `ε = 1/2`, `ρ = 19/20`, `β = 8`, `n = 300`, `d = 150` satisfy (10) for every
`n0 ≤ 66146`, while `γ^k_n < ρ` from `k = 60961` on (floating-point evaluation of the recursion).
Supersedes `MmsApsXos.theorem_F_2`. -/
theorem theorem_F_2_v2 (α ε ρ β : ℝ) (hα : 3 / 11 ≤ α) (hα' : α < 1 / 3) (hε : 0 < ε)
    (hρ1 : α + ε ≤ ρ) (hρ2 : ρ < 1) (hρ3 : ρ ≤ 3 * α + ε) (hβ3 : 3 * α + ε ≤ β) (hβ1 : β ≤ 1)
    (n n0 d : ℕ)
    (hn0 : 1 ≤ n0) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h10 : (n0 : ℝ) / n + ε * (1 / α + (1 - Real.log (3 * α)) / (2 * (1 - 3 * α))) +
        (1 - β + (12 * α - 3) * Real.log β) / (2 * (1 - 3 * α)) + d * (1 - ρ / β) / n +
        3 * ((3 * α + ε) / β - ρ / β + 1 / (d : ℝ)) / (2 * (ρ / β) * (ρ * d / β + 1)) +
        3 * (1 - (3 * α + ε) / β) / (2 * ((3 * α + ε) / β) * ((3 * α + ε) * d / β + 1)) +
        3 * β * (β / d + 4 * α) / (4 * (3 * α + ε) * α * d) +
        (β - ε - 12 * α + 3) / (2 * d * (1 - 3 * α)) ≤
      3 * (3 * α - ρ - α * Real.log (3 * α) + α * Real.log ρ) / (4 * α) +
        (1 - 3 * α + (12 * α - 3) * Real.log (3 * α)) / (2 * (1 - 3 * α))) :
    ρ ≤ gammaF α n β ε n0 := by sorry

end MmsApsXos
