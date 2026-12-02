-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.lambdaMap_thetaMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:30:41.952903+00:00
-- url     : https://prove2.me/submissions/4f556504-5eae-45ef-8439-53b54e1e343a

import Mathlib
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Definitions.hex_92.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackBaseChange
import Definitions.hex_ea.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSections
import Theorems.hex_f1.hex_f4.Thm_GroundTheory_Arith_SchemeCoh_thetaMap_unitB
import Theorems.hex_34.hex_8e.Thm_GroundTheory_Arith_SchemeCoh_polyRingInv_polyRingHom
import Theorems.hex_9d.hex_e7.Thm_GroundTheory_Arith_SchemeCoh_thetaMap_smul
import Theorems.hex_3e.hex_91.Thm_GroundTheory_Arith_SchemeCoh_lambdaMap_smul
import Theorems.hex_f3.hex_2f.Thm_P2M_GroundTheory_Arith_SchemeCoh_lambdaMap_theta__9a907572274c
import Theorems.hex_cf.hex_67.Thm_GroundTheory_Arith_SchemeCoh_pullbackUnitApp_smul_at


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
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V : X.Opens}
variable (hF : IsCoherent F) (hV : IsAffineOpen V)
include hF hV
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (x : polySec I F V) : lambdaMap I F V (thetaMap hF hV x) = x := by
  let L3 : polySec I F V →ₗ[polyRing I V] polySec I F V :=
    { toFun := fun x => lambdaMap I F V (thetaMap hF hV x)
      map_add' := fun x x' => by rw [map_add, map_add]
      map_smul' := fun s x => by
        rw [thetaMap_smul, lambdaMap_smul, polyRingInv_polyRingHom]
        rfl }
  obtain ⟨ψ, -, huniq⟩ := isBaseChangeAt_reesPolyMap (I := I) hF hV (polySec I F V)
    (unitB I F V) (fun s y => pullbackUnitApp_smul_at _ _ _ s y)
  have e1 := huniq L3 (fun y => by
    change lambdaMap I F V (thetaMap hF hV (unitB I F V y)) = _
    rw [thetaMap_unitB, lambdaMap_theta₁])
  have e2 := huniq LinearMap.id (fun y => rfl)
  exact congrArg (fun L : polySec I F V →ₗ[polyRing I V] polySec I F V => L x) (e1.trans e2.symm)
end GroundTheory.Arith.SchemeCoh
