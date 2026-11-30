-- Prove2me | Theorems.hex_44.hex_a6.Thm_ClassicalSVK_pathClassToDirectedClass_directedClassToPathClass
-- name    : ClassicalSVK.pathClassToDirectedClass_directedClassToPathClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:54:44.405985+00:00
-- url     : https://prove2.me/theorems/44a64e3c-defe-55b0-8aa0-006798a173c8
-- title:
--   Classical SVK: path Class To Directed Class directed Class To Path Class
-- statement:
--   The Classical SVK construction uses the path Class To Directed Class directed Class To Path Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Categories.lean#L67-L77
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Categories.lean#L67-L77

import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_17.hex_d3.Def_ClassicalSVK_Bridge_Categories
set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
attribute [local instance_reducible] DirectedSpace.Preorder
universe u
open ClassicalSVK
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_24
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_25
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_26
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_27
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid

theorem ClassicalSVK.pathClassToDirectedClass_directedClassToPathClass {x y : X}
    (f : Dipath.Dihomotopic.Quotient x y) :
    pathClassToDirectedClass (directedClassToPathClass f) = f := by sorry
