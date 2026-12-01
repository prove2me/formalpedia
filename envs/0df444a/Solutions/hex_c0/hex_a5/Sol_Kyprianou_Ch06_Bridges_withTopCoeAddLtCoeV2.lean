-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeAddLtCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:40:15.671743+00:00
-- url     : https://prove2.me/submissions/30672364-1b4a-48dd-9214-9204458bef54

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a < b) : ((a + c : NNReal) : WithTop NNReal) < ((b + c : NNReal) : WithTop NNReal) := by
  have hadd : a + c < b + c := by gcongr
  exact_mod_cast hadd
