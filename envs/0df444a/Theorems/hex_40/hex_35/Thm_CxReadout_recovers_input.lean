-- Prove2me | Theorems.hex_40.hex_35.Thm_CxReadout_recovers_input
-- name    : CxReadout.recovers_input
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:13:24.348118+00:00
-- url     : https://prove2.me/theorems/40358fee-1f8c-49bf-864c-2e9ccade10ac
-- title:
--   Recover an input triple from a paired retained read and two corrections
-- statement:
--   Let $h>3$ and let $\mathcal T$ be a family of three-element subsets of $\{0,\ldots,h-1\}$ containing a target triple $s$. Write $x_t\in\mathbb C$ for the input at $t$ and $d_i\in\mathbb C$ for an arbitrary baseline. Define the retained totals $R_i=\sum_{t\in\mathcal T,\ i\notin t}x_t$ and the readout $L_s(e)=(h-3)^{-1}\sum_i e_i-\tfrac12\sum_{i\in s}e_i$. Then
--
--   $$
--   L_s(d+R)-L_s(d)+\tfrac12\sum_{t\in\mathcal T:\,s\cap t=\varnothing}x_t
--   -\tfrac12\sum_{t\in\mathcal T:\,|s\cap t|=2}x_t=x_s.
--   $$
--
--   This is the retained-read algebra in the Prove2Me round-six-to-round-eight transfer trial, using the producer and correction construction from Swapnil Jain’s round-eight materials.
-- source:
--   Retained-read construction from Swapnil Jain, integer-mult-kappa, commit 5868dc701a9bec375c9dc5391d992ab3b8c35f3f, README lines 43–69, https://github.com/Swapnil-jain/integer-mult-kappa/blob/5868dc701a9bec375c9dc5391d992ab3b8c35f3f/README.md#L43-L69. Lean proof from the Prove2Me round-six-to-round-eight transfer trial.

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem CxReadout.recovers_input {h : ℕ}
    (hh : 3 < h) (s : Finset (Fin h)) (hs : s.card = 3)
    (ts : Finset (Finset (Fin h))) (triples : ∀ t ∈ ts, t.card = 3) (mem : s ∈ ts)
    (x : Finset (Fin h) → ℂ) (dirty : Fin h → ℂ) :
    let retained := fun i : Fin h => ∑ t ∈ ts, if i ∈ t then 0 else x t
    let scatter := fun e : Fin h → ℂ =>
      (1 / ((h - 3 : ℕ) : ℂ)) * (∑ i, e i) - (1 / 2) * ∑ i ∈ s, e i
    let pieces := (1 / 2 : ℂ) * (∑ t ∈ ts, if (s ∩ t).card = 0 then x t else 0) -
      (1 / 2 : ℂ) * (∑ t ∈ ts, if (s ∩ t).card = 2 then x t else 0)
    (scatter (fun i => dirty i + retained i) - scatter dirty) + pieces = x s := by sorry
