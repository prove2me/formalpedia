-- Prove2me | Theorems.hex_13.hex_20.Thm_LeungSmithContinuity_example_5A
-- name    : LeungSmithContinuity.example_5A
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:11.351117+00:00
-- url     : https://prove2.me/theorems/1320f1a6-9fc9-5da0-bf41-4551a1a4b207
-- title:
--   Example (Sec. V.A): $C(\mathcal N)=0$, $C(\mathcal M_n)\ge1$ and $\|\mathcal N-\mathcal M_n\|_\diamond\le2/\log n$ for infinite-dimensional channels
-- statement:
--   Let $H=\overline{\mathrm{span}}\{|i\rangle\}_{i\ge0}$, $H_+=\overline{\mathrm{span}}\{|i\rangle\}_{i\ge1}$, $\log$ base 2, and let $\mathcal N,\mathrm{id}_n,\mathcal M_n:T(H_+)\to T(H)$ be given by $\mathcal N(|i\rangle\langle j|)=\mathrm{Tr}(|i\rangle\langle j|)|0\rangle\langle0|$ (39), $\mathrm{id}_n(|i\rangle\langle j|)=|i\rangle\langle j|$ for $1\le i,j\le n$ and $\mathrm{Tr}(|i\rangle\langle j|)|0\rangle\langle0|$ otherwise (41)-(42), and $\mathcal M_n=(1-\frac1{\log n})\mathcal N+\frac1{\log n}\mathrm{id}_n$ (40). Then $\mathcal N$ is a channel and $C(\mathcal N)=0$; and for every $n\ge2$, $\mathrm{id}_n$ and $\mathcal M_n$ are channels,
--   $$C(\mathcal M_n)\ge1,\qquad\|\mathcal N-\mathcal M_n\|_\diamond=\tfrac1{\log n}\|\mathcal N-\mathrm{id}_n\|_\diamond\le\tfrac2{\log n},$$
--   where $C$ is the operational classical capacity (Definition 3) of channels on trace-class operators. So $C$ is not continuous for channels with infinite-dimensional output.
--
--   Differences from the source:
--   - reading: $\mathcal M_n=(1-\frac1{\log n})\mathcal N+\frac1{\log n}\mathrm{id}_n$, range of $n$ not stated → every $n\ge2$; reason: $\frac1{\log n}$ is undefined at $n=1$ ($\log1=0$), and for $n\ge2$ it lies in $(0,1]$ so $\mathcal M_n$ is a convex combination of channels
--   - reading: "Consider the channels $\mathcal N$ and $\mathcal M_n$" → conclusions that $\mathcal N$, $\mathrm{id}_n$ and $\mathcal M_n$ are channels; reason: the source asserts that these maps are channels; the Lean statement makes that claim explicit instead of assuming it
--   - encoding: $\mathcal N$ and $\mathrm{id}_n$ given on matrix units $|i\rangle\langle j|$ (Eqs. (39), (41)-(42)) → $\mathcal N(X)=\mathrm{Tr}(X)|0\rangle\langle0|$, $\mathrm{id}_n(X)=P_nXP_n+\mathrm{Tr}((1-P_n)X)|0\rangle\langle0|$; reason: the unique linear trace-norm-continuous extensions
--   - encoding: channels $T(H_+)\to T(H)$ on trace-class operators; diamond norm of Eq. (2); capacities of Definitions 3 and 5 → maps on matrices indexed by $\{i\ge1\}$ and $\mathbb N$ that are channels on trace-class matrices (trace norm = supremum over finite compressions); diamond norm in $[0,\infty]$ over finite references and states; capacities in $[-\infty,\infty]$ (`EReal`); reason: same objects: trace norms and the diamond norm are limits over finite compressions and finite references, and `EReal` avoids a junk value for an infinite capacity
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Example (Sec. V.A, p. 8), p. 8

import Mathlib
import Definitions.hex_d3.hex_e4.Def_LeungSmithContinuity_InfDim
import Definitions.hex_78.hex_7b.Def_LeungSmithContinuity_InfExamples

namespace LeungSmithContinuity

open InfDim

/-- **Example (Sec. V.A, p. 8)**. On `H = span{|i⟩}_{i≥0}` and `H₊ = span{|i⟩}_{i≥1}`, the maps
`N(|i⟩⟨j|) = Tr(|i⟩⟨j|)|0⟩⟨0|` (39), `id_n` of (41)-(42) and
`M_n = (1 − 1/log n) N + (1/log n) id_n` (40) are channels `T(H₊) → T(H)`; `C(N) = 0`, and for every
`n ≥ 2`, `C(M_n) ≥ 1` (43) while `‖N − M_n‖_⋄ = (1/log n)‖N − id_n‖_⋄ ≤ 2/log n` (44)-(45).

Formalization note: `C` is the operational classical capacity of Definition 3 for channels on
trace-class operators, valued in `EReal`; the diamond norm takes values in `[0, ∞]`; `log` is base 2;
`n ≥ 2` because `1/log n` is undefined at `n = 1`. -/
theorem example_5A :
    IsChannel exA_N ∧ classicalCapacity exA_N = 0 ∧
    ∀ n : ℕ, 2 ≤ n →
      IsChannel (idn n) ∧ IsChannel (exA_M n) ∧ 1 ≤ classicalCapacity (exA_M n) ∧
      dnorm exA_N (exA_M n) = ENNReal.ofReal (1 / Real.logb 2 n) * dnorm exA_N (idn n) ∧
      dnorm exA_N (exA_M n) ≤ ENNReal.ofReal (2 / Real.logb 2 n) := by sorry

end LeungSmithContinuity
