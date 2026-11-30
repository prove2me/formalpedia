-- Prove2me | Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:11.171018+00:00
-- url     : https://prove2.me/theorems/0130f4fc-7469-4d6f-a753-7e5e026cf1b7
-- title:
--   Finite Flat Group Scheme: points Functor obj
-- statement:
--   The Finite Flat Group Scheme construction uses the points Functor obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L178-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L178-L179

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
variable (G : FiniteFlatGroupScheme.{u, v} R)
variable {A : Type w} {B : Type w'} {C : Type*} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj (A : CommAlgCat.{w} R) :
    G.pointsFunctor.obj A = CommGrpCat.of (G.Points A) := by sorry

attribute [defeq] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
