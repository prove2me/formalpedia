-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupPairing_toDualDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:35:00.73426+00:00
-- url     : https://prove2.me/submissions/088a34b5-d6bb-40ec-9ce5-087d7998e705

import Mathlib
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Theorems.hex_98.hex_19.Thm_GroundTheory_ProfCoh_tensorHom_toDualDual_evalPairing
import Theorems.hex_39.hex_2d.Thm_GroundTheory_ProfCoh_cohomologyMap_braiding_cup
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_8b.hex_6e.Thm_GroundTheory_ProfCoh_cupPairing_apply
import Theorems.hex_04.hex_2c.Thm_GroundTheory_ProfCoh_cupPairing_cohomologyMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (D : Rep.{u} k Γ) [IsDiscreteRep D]
namespace GroundTheory.ProfCoh
theorem _root_.solution (M : Rep.{u} k Γ) [IsDiscreteRep M] [IsDiscreteRep (dualRep D M)]
    [IsDiscreteRep (dualRep D (dualRep D M))] (x : cohomology M 2)
    (y : cohomology (dualRep D M) 0) :
    cupPairing (evalPairing D (dualRep D M)) (rfl : 0 + 2 = 2) y
        ((cohomologyMap (toDualDual D M) 2).hom x) =
      cupPairing (evalPairing D M) (rfl : 2 + 0 = 2) x y := by
  calc cupPairing (evalPairing D (dualRep D M)) (rfl : 0 + 2 = 2) y
        ((cohomologyMap (toDualDual D M) 2).hom x)
      = cupPairing (evalPairing D (dualRep D M)) (rfl : 0 + 2 = 2)
          (cohomologyMap (𝟙 (dualRep D M)) 0 y) (cohomologyMap (toDualDual D M) 2 x) := by
        rw [cohomologyMap_id]
        rfl
    _ = cupPairing ((𝟙 (dualRep D M) ⊗ₘ toDualDual D M) ≫ evalPairing D (dualRep D M))
          (rfl : 0 + 2 = 2) y x := cupPairing_cohomologyMap _ _ _ _ _ _
    _ = cupPairing ((β_ (dualRep D M) M).hom ≫ evalPairing D M) (rfl : 0 + 2 = 2) y x := by
        rw [tensorHom_toDualDual_evalPairing]
    _ = cohomologyMap (evalPairing D M) 2
          (cohomologyMap (β_ (dualRep D M) M).hom 2 (cup (rfl : 0 + 2 = 2) y x)) := by
        rw [cupPairing_apply, cohomologyMap_comp]
        rfl
    _ = cupPairing (evalPairing D M) (rfl : 2 + 0 = 2) x y := by
        rw [cohomologyMap_braiding_cup (rfl : 0 + 2 = 2) (rfl : 2 + 0 = 2) y x, zero_mul, pow_zero,
          one_smul]
        rfl
end GroundTheory.ProfCoh
