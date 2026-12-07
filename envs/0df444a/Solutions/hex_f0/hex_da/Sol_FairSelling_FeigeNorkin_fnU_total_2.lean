-- Prove2me | solution 2 for FairSelling.FeigeNorkin.fnU_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:29.067542+00:00
-- url     : https://prove2.me/submissions/83e54a83-7734-4b57-9445-d32daa2b4632

import Mathlib
import Definitions.hex_32.hex_4c.Def_RequestProject_FeigeNorkin
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.FeigeNorkin
theorem solution : (∑ j, fnU j) = 108 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
