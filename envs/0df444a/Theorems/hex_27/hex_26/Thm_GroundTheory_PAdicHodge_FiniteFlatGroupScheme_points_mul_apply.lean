-- Prove2me | Theorems.hex_27.hex_26.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_points_mul_apply
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.points_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:15.300734+00:00
-- url     : https://prove2.me/theorems/2726d2d2-a516-496f-b38b-937f1832c00b
-- title:
--   Finite Flat Group Scheme: points mul apply
-- statement:
--   The Finite Flat Group Scheme construction uses the points mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L125-L126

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

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.points_mul_apply (x y : G.Points A) (h : G.H) :
    (x * y) h = lmul' R (Algebra.TensorProduct.map x.ofConv y.ofConv (comul h)) := by sorry
