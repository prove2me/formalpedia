-- Prove2me | Theorems.hex_31.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_cechH_linearMap_apply
-- name    : GroundTheory.Arith.SchemeCoh.cechH.linearMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:02:41.105529+00:00
-- url     : https://prove2.me/theorems/312a89d6-9d21-4314-90f0-e800f660323e
-- title:
--   cech H: linear Map apply
-- statement:
--   The cech H construction uses the linear Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L210-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L210-L212

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_5a.hex_ab.Thm_GroundTheory_Arith_SchemeCoh_H_linearMap_apply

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
variable {X : Scheme.{u}} {ι : Type w} (U : ι → X.Opens) (A : Type*) [CommRing A]
  [Algebra A Γ(X, ⊤)]

theorem GroundTheory.Arith.SchemeCoh.cechH.linearMap_apply {F G : X.Modules} (φ : F ⟶ G) (n : ℕ)
    (x : cechH (modulesAb F).obj U n) :
    cechH.linearMap U A φ n x = cechHMap U (modulesAbMap φ).hom n x := by sorry
