-- Prove2me | Theorems.hex_0d.hex_06.Thm_sharp_bernoulli_mixture_crossings
-- name    : sharp_bernoulli_mixture_crossings
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:43:38.236986+00:00
-- url     : https://prove2.me/theorems/0d0608f1-4ee0-53f0-893e-c7a9e3898f60
-- title:
--   Sharp crossing bound for terminally matched Bernoulli mixtures
-- statement:
--   For a Bernoulli prior with positive failure odds a, write K_a(x) = x log(x)/(x+a) − log((x+a)/(1+a)) for the KL budget after multiplicative odds tilt x>1. Let two distinct probability mixtures be supported on a finite set of m distinct positive shifts and have equal limiting budget at infinity. Their budget difference has at most m−2 roots above 1, counted with analytic multiplicity. For every m≥3, there exist such probability mixtures with exactly m−2 roots above 1, all of them simple.
-- source:
--   Formalized research result, inventory entry S01-02.

import Definitions.hex_31.hex_c0.Def_B66S0102
open scoped BigOperators
open Set Filter Topology
open TiltComparison

theorem sharp_bernoulli_mixture_crossings : (∀ (s : Finset ℝ) (u v : ℝ→ℝ), (∀ a∈s,0<a) → probabilities s u → probabilities s v → (∃ a∈s,u a≠v a) → terminalBudget s (fun a => u a-v a)=0 → rootBound (mixture s (fun a => u a-v a)) 1 (s.card-2)) ∧ (∀ m : ℕ,3≤m → ∃ (s : Finset ℝ) (u v : ℝ→ℝ) (R : Finset ℝ), s.card=m ∧ (∀ a∈s,0<a) ∧ probabilities s u ∧ probabilities s v ∧ (∃ a∈s,u a≠v a) ∧ terminalBudget s (fun a => u a-v a)=0 ∧ R.card=m-2 ∧ (∀ x,1<x → (mixture s (fun a => u a-v a) x=0 ↔ x∈R)) ∧ (∀ x∈R,1<x ∧ analyticOrderAt (mixture s (fun a => u a-v a)) x=1)) := by sorry
