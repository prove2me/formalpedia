-- Prove2me | solution 1 for FairSelling.TPSSefxCounterexample.exV_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:41:11.143192+00:00
-- url     : https://prove2.me/submissions/cf56ae7b-7e46-46b4-85c7-f513ad485223

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_35.hex_7f.Def_RequestProject_TPSSefxExamples
import Theorems.hex_23.hex_2c.Thm_FairSelling_TPSSefxCounterexample_exv_nonneg

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.TPSSefxCounterexample
namespace FairSelling.TPSSefxCounterexample
theorem _root_.solution : ∀ i g, 0 ≤ exV i g := fun _ => exv_nonneg
end FairSelling.TPSSefxCounterexample
