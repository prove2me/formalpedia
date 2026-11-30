-- Prove2me | solution 1 for Metric.HasCoveringExponent.coveringNumber_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:21:01.245817+00:00
-- url     : https://prove2.me/submissions/f34dbaad-1c67-4bad-9283-e069d179a90c

import Definitions.hex_d2.hex_c4.Def_SourceProof_acdc5e11b91fe780f975aa64
import Definitions.hex_d0.hex_27.Def_BrownianMotion_P2MCompat_Mathlib_Topology_MetricSpace_CoveringExponent_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Sets with bounded covering exponent

A property of sets in a pseudoemetric space that bounds the growth of their covering numbers as the
radius of the balls goes to zero.
This will be used in the proof of the Kolmogorov-Chentsov theorem, that gives a sufficient condition
for a stochastic process to have a modification with Hölder continuous paths.

## Main definitions

* `HasCoveringExponent A c d` : a set `A` in a pseudoemetric space has bounded covering number with
  constant `c` and exponent `d` if it has finite diameter and for all `ε ∈ (0, diam(A)]`,
  the covering number of `A` at scale `ε` is bounded by `c * ε^{-d}`.

## Main statements

* `HasCoveringExponent.subset`: if `A` has bounded covering exponent with constant `c` and
  exponent `d`, then any subset of `A` has bounded covering exponent with constant `2^d * c` and
  exponent `d`.

-/


open scoped ENNReal NNReal

open Metric

variable {T : Type*} [PseudoEMetricSpace T] {A B : Set T} {c : ℝ≥0∞} {ε : ℝ≥0} {d : ℝ}

theorem solution (h : HasCoveringExponent A c d) (hε_ne : ε ≠ 0)
    (hc : c ≠ ∞) (hd : 0 ≤ d) :
    coveringNumber ε A < ⊤ := by
  first
  | exact Prove2MeSourceProof.h_acdc5e11b91fe780f975aa64
  | apply Prove2MeSourceProof.h_acdc5e11b91fe780f975aa64 <;> assumption
