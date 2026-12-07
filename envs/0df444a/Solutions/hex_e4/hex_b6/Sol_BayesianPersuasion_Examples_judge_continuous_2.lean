-- Prove2me | solution 2 for BayesianPersuasion.Examples.judge_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:51.892218+00:00
-- url     : https://prove2.me/submissions/514c813c-cb4e-44d7-b10f-eedeeb3f62ba

module
public import Definitions.hex_e4.hex_77.Def_BayesianPersuasion_Theorems
public import Definitions.hex_fb.hex_f4.Def_BayesianPersuasion_Examples
set_option autoImplicit true
@[expose] public section
public section
open BayesianPersuasion BayesianPersuasion.Examples
open Set Finset
attribute [local instance] BayesianPersuasion.Examples._p2m_local_instance_545c504162_17
theorem solution (ω : Fin 2) : Continuous (fun a => judge a ω) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
