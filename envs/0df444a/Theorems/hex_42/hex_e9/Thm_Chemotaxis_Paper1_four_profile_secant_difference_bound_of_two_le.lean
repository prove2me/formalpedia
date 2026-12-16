-- Prove2me | Theorems.hex_42.hex_e9.Thm_Chemotaxis_Paper1_four_profile_secant_difference_bound_of_two_le
-- name    : Chemotaxis.Paper1.four_profile_secant_difference_bound_of_two_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:59:02.688862+00:00
-- url     : https://prove2.me/theorems/42e9df7e-de81-5161-bfc5-d6989fd3e5f4
-- title:
--   Lipschitz bound for power secants with exponent at least two
-- statement:
--   Let $m\ge 2$ be a real exponent and $M\ge 0$ a real upper bound. Take four real endpoints $a_1,a_2,b_1,b_2\in[0,M]$. For $s,r\in[0,M]$, define the power secant $D_m(s,r)$ as $(s^m-r^m)/(s-r)$ when $s\ne r$ and as $ms^{m-1}$ when $s=r$. The absolute difference of the two secants satisfies
--   $$
--   |D_m(a_2,a_1)-D_m(b_2,b_1)|\le m(m-1)M^{m-2}\bigl(|a_1-b_1|+|a_2-b_2|\bigr).
--   $$
--
--   This bound quantifies the dependence of the power secant on both endpoints in the sum of their absolute deviations, including when either pair has coincident endpoints.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFourProfilePower.lean, lines 252-382, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.four_profile_secant_difference_bound_of_two_le
    {m M a2 b2 a1 b1 : ℝ}
    (hm2 : 2 ≤ m) (hM : 0 ≤ M)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient m a2 a1 -
        meanCoefficient m b2 b1| ≤
      m * (m - 1) * M ^ (m - 2) *
        (|a1 - b1| + |a2 - b2|) := by sorry
