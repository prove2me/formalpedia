-- Prove2me | Theorems.hex_09.hex_a0.Thm_StudentTeacher976_Adaptivity_scaled_average_teacher_deficit_good_pair_degree
-- name    : StudentTeacher976.Adaptivity.scaled_average_teacher_deficit_good_pair_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:48:07.58045+00:00
-- url     : https://prove2.me/theorems/09a006a7-9b6e-50b1-a593-9af8c29b6d3c
-- title:
--   Good-pair degree from a scaled average teacher deficit
-- statement:
--   Fix a shaped tuple student, a witness presentation $W$, positive width $k$ and query count $q$, and a finite set $U$ of positive $n$-bit words with $N=|U|\ge k$. Let $\ell(V)$ be the length of the actual fixed-teacher run on a $k$-element set $V$. Let $d,s$ be nonnegative integers. Assume
--
--   $$\binom Nk d\le s\sum_{\substack{V\subseteq U\\|V|=k}}(k-\ell(V)).$$
--
--   Then some reference set $S\subseteq U$ of size $k-1$ has good-pair degree $D$ satisfying
--
--   $$d(N-k+1)\le skD.$$
--
--   When $s>0$, the hypothesis says that the average actual trace deficit is at least $d/s$. This scaled form supports positive fractional average deficits, including values below one. At $s=1$ it recovers the integer-average degree bound. The formal inequality also covers zero parameters without dividing by them.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20, exact omitted-coordinate counts and good-pair incidence averaging after Claim3.1. Scaled quantitative generalization clearing the denominator in an average-deficit lower bound.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.scaled_average_teacher_deficit_good_pair_degree {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d s : ℕ) (hk : 0<k) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n) (hku : k≤U.card)
    (haverage : U.card.choose k*d ≤ s *
      (∑ V ∈ U.powersetCard k, (k-(fixedTrace W f q (V.sort (·≤·)) k).length))) :
    ∃S⊆U,S.card=k-1 ∧
      d*(U.card-k+1) ≤ s * k *(U.filter fun x=>x∉S ∧ GoodPair W n k q f S x).card := by sorry
