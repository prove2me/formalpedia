-- Prove2me | Theorems.hex_2b.hex_17.Thm_AutobidInapprox_pacing_dominated_iff
-- name    : AutobidInapprox.pacing_dominated_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:45:56.57919+00:00
-- url     : https://prove2.me/theorems/2b1710dc-cd68-5d1c-8683-77dd3d50b5b6
-- title:
--   Checking pacing domination at the two extreme profiles
-- statement:
--   This is the remark after Definition 4.6 (p. 21): verifying whether an interval of multipliers is pacing dominated is straightforward by monotonicity, because only two extreme profiles of the other autobidders' multipliers need to be checked.
--
--   Consider an autobidding instance with nonnegative values $v_{i'j}\ge 0$ and multiplier cap $M$. Fix an autobidder $i$ and a multiplier $m_i\ge 1$. By Definition 4.6, the interval $[1,m_i]$ is *pacing dominated* if there is $m'\in(m_i,M]$ such that, for every profile of the other autobidders' multipliers $m_{i'}\in[1,M]$ and every item $j$, if $i$ obtains $j$ with multiplier $m'$ (that is, $m_{i'}v_{i'j}\le m'v_{ij}$ for all $i'\ne i$), then $i$ strictly outbids everyone with multiplier $1$ (that is, $m_{i'}v_{i'j}<v_{ij}$ for all $i'\ne i$).
--
--   The theorem states that $[1,m_i]$ is pacing dominated if and only if there is $m'\in(m_i,M]$ such that, for every item $j$,
--   $$\Bigl(\forall i'\ne i:\ v_{i'j}\le m'\,v_{ij}\Bigr)\ \Longrightarrow\ \Bigl(\forall i'\ne i:\ M\,v_{i'j}<v_{ij}\Bigr).$$
--   In words: every item that $i$ can win with $m'$ when all other autobidders bid minimally (multiplier $1$) must also be won by $i$ with multiplier $1$ when all other autobidders bid maximally (multiplier $M$).
--
--   The condition quantifies over finitely many items and no multiplier profiles, so the preprocessing step that restricts each autobidder to pacing undominated multipliers, and the safe multiplier $m_{{\rm safe},i}$ of Definition 4.7, rest on an explicit test.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 21, remark after Definition 4.6 ('verifying whether a given interval [1, m_i] is pacing dominated by a multiplier m'_i is straightforward using monotonicity')

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Checking pacing domination by monotonicity** (arXiv:2602.09110v1, p. 21, remark after
Definition 4.6). With nonnegative values and `m_i ≥ 1`, the interval `[1, m_i]` is pacing dominated
iff some `m' ∈ (m_i, M]` passes the two-extremes test: on every item that `i` obtains with `m'`
when all other autobidders bid minimally (multiplier `1`), `i` also strictly outbids all others
with multiplier `1` when they bid maximally (multiplier `M`). -/
theorem pacing_dominated_iff {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (i : N) (mi : ℝ)
    (hmi : 1 ≤ mi) (hv : ∀ i j, 0 ≤ I.val i j) :
    I.PacingDominated i mi ↔ ∃ m', mi < m' ∧ m' ≤ I.M ∧
      ∀ j, (∀ i', i' ≠ i → I.val i' j ≤ m' * I.val i j) →
        ∀ i', i' ≠ i → I.M * I.val i' j < I.val i j := by
  sorry

end AutobidInapprox
