-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_surjective_quotPow__app_5df44955eae8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:23.000485+00:00
-- url     : https://prove2.me/submissions/2b46ea35-3b62-4c16-9537-2c4faa877078

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)
variable [F.IsQuasicoherent]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) (n : ℕ) :
    Function.Surjective ((quotPowπ I F n).app V) :=
  surjective_cokernel_π_app _ hV
end GroundTheory.Arith.SchemeCoh
