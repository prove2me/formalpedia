-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.refutable_graph_complement_in_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:41:00.886634+00:00
-- url     : https://prove2.me/submissions/6cef7359-a4ac-4050-aa81-1fe08d7a2b3f

import Theorems.hex_ab.hex_87.Thm_StudentTeacher976_Adaptivity_refutable_presentation_iff_sigma_graph_complement
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) :=
  (refutable_presentation_iff_sigma_graph_complement i R P.answerBound P.total P.bounded).mp ⟨P⟩
