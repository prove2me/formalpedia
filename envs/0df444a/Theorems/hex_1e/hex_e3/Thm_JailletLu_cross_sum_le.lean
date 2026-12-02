-- Prove2me | Theorems.hex_1e.hex_e3.Thm_JailletLu_cross_sum_le
-- name    : JailletLu.cross_sum_le
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-10-30T01:32:18.317806+00:00
-- url     : https://prove2.me/theorems/1ee352fc-94aa-47ea-9e98-886cf2b5837a
-- title:
--   §5.4: $\sum_{a_1\in A^*_a}g(f_{a_1},m_{a_1,a})\le e^{-1}(s_a-\beta_a)+g(1,\beta_a)$
-- statement:
--   **Setting.** Let $A$ (advertisers) and $I$ (impression types) be finite sets, $E\subseteq A\times I$ the edges of the bipartite graph ($a\sim i$ when $(a,i)\in E$), $r_i\le 1$ the arrival rate of type $i$ (the standing assumption of §5), and $n$ the number of requests. Let $f=(f_{a,i})$ be a feasible point of LP (4), extended by the dummy advertiser $a_d$ with $f_{a_d,i}=r_i-\sum_{a}f_{a,i}$ and the convention $f_{a_d}=1$, and write $f_a=\sum_{i\sim a}f_{a,i}$. Fix, for every type $i$, any order $a_1,\dots,a_k$ of the advertisers interested in $i$ (the dummy included). The list numbers $m^i_{b,c}$ and $m_{b,c}=\sum_i m^i_{b,c}$ ($b,c\in A^*=A\cup\{a_d\}$) are those of the §5.3 construction, and for $a\in A$: $A^*_a=A^*\setminus\{a\}$, $\beta_a=\max_{a_1\in A^*_a}m_{a,a_1}$, $s_a=\sum_{a_1\in A^*_a}m_{a,a_1}$.
--
--   Then for every advertiser $a\in A$, with $f_{a_d}=1$,
--   $$
--   \sum_{a_1\in A^*_a}g(f_{a_1},m_{a_1,a})\ \le\ e^{-1}(s_a-\beta_a)+g(1,\beta_a).
--   $$
--   The summand of a maximizing neighbour $a_1^*$ (with $m_{a_1^*,a}=\beta_a$) is bounded by $g(1,\beta_a)$, and every other summand by $e^{-1}m_{a_1,a}$ through inequality (5).
--
--   Differences from the source:
--   - reading: the order a_1, …, a_k of the advertisers interested in i is not fixed → every admissible order: a duplicate-free list of exactly the interested advertisers, dummy included; reason: the paper fixes no order; the statement holds for every one
--   - reading: x ± r_i/2 ∈ [Σ_{l<k} f_{a_l,i}, Σ_{l≤k} f_{a_l,i}] → rot(x) = x + r_i/2 if x < r_i/2, else x − r_i/2, with closed intervals; reason: for x ∈ [0, r_i] this is the one of x ± r_i/2 lying in [0, r_i] (both only at x = r_i/2); interval endpoints have measure 0
--   - encoding: m^i_{b,c}, the expected number of requests of type i whose list is ⟨b, c⟩ → Lebesgue measure of {x ∈ [0, r_i] : x ∈ J_i(b), rot(x) ∈ J_i(c)}; reason: n requests, type i with probability r_i/n, x uniform on [0, r_i]: n · (r_i/n) · |·|/r_i = |·|; same values, the probability space is not built
--   - generalization: f the solution of LP (4) used by the algorithm, with Σ_i r_i = n → f any feasible point of LP (4); Σ_i r_i = n not assumed; reason: optimality and the normalization are never used; the paper's f is feasible, so the statement specializes to it
--   - reading: the middle term g(f_{a1}, β_a) of Σ_{A*_a\{a1*}} g(f_{a1}, m_{a1,a}) + g(f_{a1}, β_a) → the summand g(f_{a1*}, m_{a1*,a}) of the maximizing neighbour, which equals g(f_{a1*}, β_a) by symmetry; the regrouping itself is not stated; reason: the printed a1 is the bound variable a1* removed from the sum
-- source:
--   Jaillet and Lu, Online Stochastic Matching: New Algorithms with Better Bounds, accepted manuscript (revised June 2013) of Mathematics of Operations Research (2014), doi:10.1287/moor.2013.0621, §5.4, p. 15 (unnumbered)

import Mathlib
import Definitions.hex_5c.hex_64.Def_JailletLu_LP4Feasible
import Definitions.hex_5e.hex_dc.Def_JailletLu_IsAdmissibleOrder
import Definitions.hex_f8.hex_f4.Def_JailletLu_fTot
import Definitions.hex_fe.hex_ab.Def_JailletLu_fStar
import Definitions.hex_71.hex_5e.Def_JailletLu_m
import Definitions.hex_99.hex_f3.Def_JailletLu_Astar
import Definitions.hex_f1.hex_0f.Def_JailletLu_beta
import Definitions.hex_45.hex_f2.Def_JailletLu_sA
import Definitions.hex_8a.hex_83.Def_JailletLu_g

namespace JailletLu

/-- **The upper bound on the cross sum** (unnumbered).
Jaillet and Lu, *Online Stochastic Matching: New Algorithms with Better Bounds*, accepted
manuscript (revised June 2013) of Mathematics of Operations Research (2014), doi:10.1287/moor.2013.0621, §5.4, p. 15: "On the other hand, from inequality (5), Σ_{a1∈A*_a} g(f_{a1}, m_{a1,a}) =
Σ_{a1∈A*_a\{a1*}} g(f_{a1}, m_{a1,a}) + g(f_{a1}, β_a) ≤ e^{−1}(s_a − β_a) + g(1, β_a)."

Setting (§5, p. 12 and §5.3, p. 13): `r_i ≤ 1` for every type (the standing assumption of §5), `f`
feasible for LP (4) with parameter `n`, and an admissible order of the interested advertisers for
every type (any order: the paper fixes none). The list numbers are those of the §5.3 construction.
Conclusion, for every advertiser `a`:
`Σ_{b ∈ A*_a} g(f_b, m_{b,a}) ≤ e^{−1}(s_a − β_a) + g(1, β_a)`, with `f_{a_d} = 1`.

**Formalization Note.** The printed middle term `g(f_{a1}, β_a)` is the summand of the maximizing
neighbour `a1*`, i.e. `g(f_{a1*}, m_{a1*,a})` with `m_{a1*,a} = β_a` by symmetry (a reading); the
middle expression is a regrouping of the left side and is not stated separately. -/
theorem cross_sum_le {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (E : Set (A × I)) (r : I → ℝ) (hr : ∀ i, r i ≤ 1) (n : ℕ) (f : A → I → ℝ)
    (hf : LP4Feasible E r n f) (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord) (a : A) :
    ∑ b ∈ Astar a, g (fStar f b) (m r f ord b (some a)) ≤
      Real.exp (-1) * (sA r f ord a - beta r f ord a) + g 1 (beta r f ord a) := by sorry

end JailletLu
