-- Prove2me | Theorems.hex_46.hex_dd.Thm_GroundTheory_Arith_SchemeCoh_cechHLinearEquivH_apply
-- name    : GroundTheory.Arith.SchemeCoh.cechHLinearEquivH_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:10.379237+00:00
-- url     : https://prove2.me/theorems/46dd4cf9-29f9-5c66-adab-12e999e3d591
-- title:
--   Scheme Coh: cech HLinear Equiv H apply
-- statement:
--   The Scheme Coh construction uses the cech HLinear Equiv H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/NaturalLeray.lean#L257-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/NaturalLeray.lean#L257-L259

import Mathlib
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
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
variable {X : TopCat.{u}}
variable {X : Scheme.{u}}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})] {ι : Type w}
  (U : ι → X.Opens) (hU : iSup U = ⊤)
  (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a)))
variable (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]

theorem GroundTheory.Arith.SchemeCoh.cechHLinearEquivH_apply (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : cechH (modulesAb F).obj U n) :
    cechHLinearEquivH U hU hUaff A F n x = cechHAddEquivH U hU hUaff F n x := by sorry
