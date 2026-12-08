-- Prove2me | solution 3 for BayesianPersuasion.Examples.judge_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:18.763588+00:00
-- url     : https://prove2.me/submissions/17d60fea-e990-4d49-bb11-9fb968c8c2b7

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold judge; first | fun_prop | continuity | measurability | simp_all | aesop)
