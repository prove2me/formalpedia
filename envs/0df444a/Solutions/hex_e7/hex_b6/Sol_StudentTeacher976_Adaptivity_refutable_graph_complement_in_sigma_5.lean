-- Prove2me | solution 5 for StudentTeacher976.Adaptivity.refutable_graph_complement_in_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:28:10.224776+00:00
-- url     : https://prove2.me/submissions/190a40e3-8ce2-412b-9c43-1ad90fc558cb

import Theorems.hex_a8.hex_75.Thm_StudentTeacher976_Adaptivity_bounded_universal_relation_graph_complement
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) :=
  bounded_universal_relation_graph_complement i R P.test P.refutationLength P.efficient P.represents
