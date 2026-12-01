-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.finiteSubsetOfFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:12:06.371304+00:00
-- url     : https://prove2.me/submissions/2eb4195d-4849-4d19-9ecb-bbdd053acde5

import Mathlib
set_option autoImplicit false
theorem solution {α : Type} (s t : Set α)
    (hsub : s ⊆ t) (hfin : t.Finite) : s.Finite :=
  hfin.subset hsub
