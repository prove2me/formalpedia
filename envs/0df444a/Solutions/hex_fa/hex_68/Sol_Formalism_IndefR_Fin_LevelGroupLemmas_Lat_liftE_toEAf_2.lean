-- Prove2me | solution 2 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.liftE_toEAf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:49:55.177771+00:00
-- url     : https://prove2.me/submissions/3425a630-99a8-4b0f-9c59-8da79c688e87

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
theorem parts_inj_aux {F E A B : Type} [Field F] [AddCommGroup E] [Module F E] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (z : (A × B) ⊗[F] E)
    (h1 : TensorProduct.map (LinearMap.fst F A B) (LinearMap.id : E →ₗ[F] E) z = 0)
    (h2 : TensorProduct.map (LinearMap.snd F A B) (LinearMap.id : E →ₗ[F] E) z = 0) : z = 0 := by
  have key : ∀ w : (A × B) ⊗[F] E, TensorProduct.prodLeft F F A B E w =
      (TensorProduct.map (LinearMap.fst F A B) LinearMap.id w,
        TensorProduct.map (LinearMap.snd F A B) LinearMap.id w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | tmul r e => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; rfl
  apply (TensorProduct.prodLeft F F A B E).injective
  rw [key, h1, h2, map_zero]; rfl

theorem inf_lift_aux (D : D7) (y : Af D.host.F ⊗[D.host.F] D.host.E) : infPart D (lift y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => rw [lift_zero, map_zero]
  | tmul b e =>
    show (fstA D.host.F (pairA D.host.F 0 b)) ⊗ₜ[D.host.F] e = 0
    exact TensorProduct.zero_tmul _ _
  | add x y hx hy => rw [lift_add, map_add, hx, hy, add_zero]

theorem fin_lift_aux (D : D7) (y : Af D.host.F ⊗[D.host.F] D.host.E) : finPart D (lift y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [lift_zero, map_zero]
  | tmul b e => rfl
  | add x y hx hy => rw [lift_add, map_add, hx, hy]

theorem eq_lift_aux (D : D7) (x : AE D) (hx : infPart D x = 0) : x = lift (finPart D x) := by
  refine sub_eq_zero.1 (parts_inj_aux (A := Ainf D.host.F) (B := Af D.host.F) _
    (show infPart D (x - lift (finPart D x)) = 0 by rw [map_sub, hx, inf_lift_aux, sub_self])
    (show finPart D (x - lift (finPart D x)) = 0 by rw [map_sub, fin_lift_aux, sub_self]))
theorem solution (x : AE D) (hx : infPart D x = 0) : liftE (toEAf D x) = x := by
  have hc : ∀ y : Af D.host.F ⊗[D.host.F] D.host.E,
      Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)
        (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E y) = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b e => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  show lift (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E (finPart D x))) = x
  rw [hc]
  exact (eq_lift_aux D x hx).symm

