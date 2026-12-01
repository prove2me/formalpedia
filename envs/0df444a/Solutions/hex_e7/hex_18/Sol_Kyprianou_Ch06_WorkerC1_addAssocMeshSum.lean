-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addAssocMeshSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:19:12.254762+00:00
-- url     : https://prove2.me/submissions/0afc7314-82b4-4396-ab0d-9e8af1935f1b

import Mathlib
set_option autoImplicit false
theorem solution (a b c : Real) : a + b + c = a + (b + c) :=
  add_assoc a b c
