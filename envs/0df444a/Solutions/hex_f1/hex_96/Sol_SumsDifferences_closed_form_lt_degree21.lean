-- Prove2me | solution 1 for SumsDifferences.closed_form_lt_degree21
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:54.451792+00:00
-- url     : https://prove2.me/submissions/fa094824-102d-4509-abcf-93ebf03caf9d

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution :
    (13524 * exp 1 - 7359) / (9451 * exp 1 - 3286) < 50808459084 / 38714944141 := by
  have hE := Real.exp_one_lt_d9
  have hE' := Real.exp_one_gt_d9
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith
end SumsDifferences
