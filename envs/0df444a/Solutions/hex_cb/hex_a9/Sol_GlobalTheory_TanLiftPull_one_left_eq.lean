-- Prove2me | solution 1 for GlobalTheory.TanLiftPull.one_left_eq
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:17:45.999991+00:00
-- url     : https://prove2.me/submissions/3f6432ed-0a33-4d67-af1f-933375f988f1

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section

theorem solution {S : Scheme.{0}} (A : Over S) (G : Over S) [GrpObj G] :
    (1 : A ⟶ G).left = A.hom ≫ η[G].left := by
  exact Scheme.Hom.ext' rfl
