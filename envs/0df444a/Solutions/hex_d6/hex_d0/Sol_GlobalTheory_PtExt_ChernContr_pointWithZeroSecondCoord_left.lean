-- Prove2me | solution 1 for GlobalTheory.PtExt.ChernContr.pointWithZeroSecondCoord_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:18:56.406484+00:00
-- url     : https://prove2.me/submissions/ab57ffea-1bab-4bd6-840d-4de54c9eeced

import Mathlib
import Definitions.hex_b5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocCocOf
import Definitions.hex_e8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorContractionTwoCochainProduct
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PreimageEqTopOfSurjective
import Definitions.hex_47.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCocycleTangentContractionCohomologousTorsor
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.ChernContr
variable {R : Type} [CommRing R] {A B : Over (Sp R)} [GrpObj A] [GrpObj B]
namespace GlobalTheory.PtExt.ChernContr
theorem _root_.solution {D : Type} [CommRing D] [Algebra R D] (x : Pt A D) :
    (pt0 B x).left = x.left ≫ (AbDual.inl A B).left := by
  rw [← Over.comp_left, pt0, AbDual.inl, comp_lift, Category.comp_id, MonObj.comp_one]
end GlobalTheory.PtExt.ChernContr
