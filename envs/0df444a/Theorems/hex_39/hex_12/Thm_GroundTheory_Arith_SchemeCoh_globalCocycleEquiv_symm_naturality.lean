-- Prove2me | Theorems.hex_39.hex_12.Thm_GroundTheory_Arith_SchemeCoh_globalCocycleEquiv_symm_naturality
-- name    : GroundTheory.Arith.SchemeCoh.globalCocycleEquiv_symm_naturality
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:43:32.071482+00:00
-- url     : https://prove2.me/theorems/39124b40-6b59-5214-a980-a98f3f4dc7f4
-- title:
--   Scheme Coh: global Cocycle Equiv symm naturality
-- statement:
--   The Scheme Coh construction uses the global Cocycle Equiv symm naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L149-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L149-L160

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

theorem GroundTheory.Arith.SchemeCoh.globalCocycleEquiv_symm_naturality (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P)
    (hP' : Presheaf.IsSheaf (Opens.grothendieckTopology X) P') (hU : iSup U = ⊤) (φ : P ⟶ P')
    (σ : cocycles P U 0) :
    (globalCocycleEquiv P' U hP' hU).symm (cocyclesMap U φ 0 σ) =
      φ.app _ ((globalCocycleEquiv P U hP hU).symm σ) := by sorry
