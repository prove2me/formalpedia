-- Prove2me | solution 1 for GlobalTheory.T.exists_additiveStructure_of_primitiveDeRhamClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:18:18.32185+00:00
-- url     : https://prove2.me/submissions/be90b449-190a-4d74-b55b-954556a74cdb

import Mathlib
import Definitions.hex_e6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveStructureOfPrimitiveDeRhamClass
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveStructureOfPrimitiveDeRhamClassStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_91.hex_e5.Thm_GlobalTheory_PtExt_exists_isAdd_of_mem_primDR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (f : Z1 (O (dp0 R) (A.hom ≫ 𝟙 _))), CatCoh.H1.mk _ f ∈ primDR A → ∃ g : Fn2 A, IsAdd (fv f) g := by
  first | exact @GlobalTheory.PtExt.exists_isAdd_of_mem_primDR | exact GlobalTheory.PtExt.exists_isAdd_of_mem_primDR | (intros; apply GlobalTheory.PtExt.exists_isAdd_of_mem_primDR <;> assumption)
end _root_.GlobalTheory.T
