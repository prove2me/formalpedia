-- Prove2me | Theorems.hex_43.hex_5c.Thm_GroundTheory_Arith_SchemeCoh_cechHZeroEquivH_naturality
-- name    : GroundTheory.Arith.SchemeCoh.cechHZeroEquivH_naturality
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:51:33.482606+00:00
-- url     : https://prove2.me/theorems/435cb9ce-7b1e-5408-94c9-095242efd53e
-- title:
--   Scheme Coh: cech HZero Equiv H naturality
-- statement:
--   The Scheme Coh construction uses the cech HZero Equiv H naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L164-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L164-L172

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
variable {P P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

theorem GroundTheory.Arith.SchemeCoh.cechHZeroEquivH_naturality {G G' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (φ : G ⟶ G') (hU : iSup U = ⊤) (x : cechH G.obj U 0) :
    cechHZeroEquivH G' U hU (cechHMap U φ.hom 0 x) =
      Sheaf.H.map.{w'} φ 0 (cechHZeroEquivH G U hU x) := by sorry
