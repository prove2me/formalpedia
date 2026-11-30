-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_finite_H_X__e868f55d8f16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:16.659772+00:00
-- url     : https://prove2.me/submissions/82839c98-a39e-4b2c-bf25-1aa54bc21887

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Theorems.hex_46.hex_a5.Thm_GroundTheory_Arith_SchemeCoh_shortExact_abSC
import Theorems.hex_23.hex_01.Thm_GroundTheory_Arith_SchemeCoh_finite_of_exact_noetherian
import Theorems.hex_78.hex_53.Thm_P2M_GroundTheory_Arith_SchemeCoh_H_exact__598dfd24061d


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {X : Scheme.{u}}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
  {S : ShortComplex X.Modules} (hS : S.ShortExact)
include hS
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [IsNoetherianRing A] (p : ℕ)
    [Module.Finite A (Sheaf.H.{w'} (modulesAb S.X₂) p)]
    [Module.Finite A (Sheaf.H.{w'} (modulesAb S.X₁) (p + 1))] :
    Module.Finite A (Sheaf.H.{w'} (modulesAb S.X₃) p) :=
  finite_of_exact_noetherian (H.linearMap A S.g p) (H.δLinear A (shortExact_abSC hS) p)
    fun y hy => H.exact₃ (shortExact_abSC hS) rfl y hy
end GroundTheory.Arith.SchemeCoh
