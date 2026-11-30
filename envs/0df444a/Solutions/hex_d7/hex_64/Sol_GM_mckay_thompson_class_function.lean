-- Prove2me | solution 1 for GM.mckay_thompson_class_function
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-30T09:38:42.97728+00:00
-- url     : https://prove2.me/submissions/e5ed5587-3f4f-4d22-8f0e-2834e562659d

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

theorem solution (G : Type) [Group G] (A : GM.McKayThompsonAssignment G)
    (g k : G) : A.T (k * g * k⁻¹) = A.T g := by
  exact funext (A.hconj g k)
