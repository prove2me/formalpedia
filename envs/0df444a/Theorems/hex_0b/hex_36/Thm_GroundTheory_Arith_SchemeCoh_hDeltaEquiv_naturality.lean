-- Prove2me | Theorems.hex_0b.hex_36.Thm_GroundTheory_Arith_SchemeCoh_hDeltaEquiv_naturality
-- name    : GroundTheory.Arith.SchemeCoh.hDeltaEquiv_naturality
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:43:33.563395+00:00
-- url     : https://prove2.me/theorems/0b36e380-9112-570c-8e82-d98455536ba2
-- title:
--   Scheme Coh: h Delta Equiv naturality
-- statement:
--   The Scheme Coh construction uses the h Delta Equiv naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L137-L141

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
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S')

theorem GroundTheory.Arith.SchemeCoh.hDeltaEquiv_naturality [Injective S.X₂] [Injective S'.X₂] (m : ℕ)
    (x : Sheaf.H.{w'} S.X₃ (m + 1)) :
    hDeltaEquiv hS' m (Sheaf.H.map α.τ₃ (m + 1) x) =
      Sheaf.H.map α.τ₁ (m + 2) (hDeltaEquiv hS m x) := by sorry
