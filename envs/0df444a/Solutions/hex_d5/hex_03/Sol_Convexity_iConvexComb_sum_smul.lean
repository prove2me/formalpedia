-- Prove2me | solution 1 for Convexity.iConvexComb_sum_smul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:05.999832+00:00
-- url     : https://prove2.me/submissions/cf1e659d-3777-43f1-9917-f20f0fc3203a

import Definitions.hex_33.hex_d7.Def_SourceProof_a755254fb8ea7e90f5f58197
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

theorem solution {E : Type*} (a : StdSimplex R M) (b : M → StdSimplex R N) (f : N → E)
    [AddCommGroup E] [Module R E] [IsDomain R] :
    (iConvexComb a b).weights.sum (fun m cwm ↦ cwm • f m) =
  a.weights.sum (fun i wi ↦ wi • (b i).weights.sum (fun m bm ↦ bm • f m)) := by
  first
  | exact Prove2MeSourceProof.h_a755254fb8ea7e90f5f58197
  | apply Prove2MeSourceProof.h_a755254fb8ea7e90f5f58197 <;> assumption
