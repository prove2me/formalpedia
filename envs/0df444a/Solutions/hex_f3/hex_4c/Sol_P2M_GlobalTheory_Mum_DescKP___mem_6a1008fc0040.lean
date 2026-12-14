-- Prove2me | solution 1 for P2M_GlobalTheory_Mum_DescKP___mem_6a1008fc0040
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:52:05.095308+00:00
-- url     : https://prove2.me/submissions/2dff8d03-9145-4067-819c-1753df2ecd2b

import Mathlib

open AlgebraicGeometry CategoryTheory

theorem solution {X : Scheme.{0}} (U : X.Opens) (x : U.toScheme) : U.ι x ∈ U := by
  have h : U.ι x ∈ Set.range U.ι := Set.mem_range_self x
  rw [U.range_ι] at h
  exact h
