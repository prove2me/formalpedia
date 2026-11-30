-- Prove2me | solution 1 for GlobalTheory.InsepDescent.stable_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:47:53.298648+00:00
-- url     : https://prove2.me/submissions/e37415aa-729e-4a47-bd95-0619eacaf0fa

import Mathlib
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Definitions.hex_6d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibre
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_d6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparable
import Theorems.hex_81.hex_e7.Thm_GlobalTheory_TorusGrading_top_le_act
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.SplitTorus
noncomputable section
open GlobalTheory GlobalTheory.InsepDescent
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {G' : Over S'}
  [GrpObj G'] {F : G'.left ⟶ G.left} {i : splitTorus S X ⟶ G} {i' : splitTorus S' X ⟶ G'}
namespace GlobalTheory.InsepDescent
theorem _root_.solution {V : G.left.Opens}
    (hV : (snd (splitTorus S X) G).left ⁻¹ᵁ V ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ V)
    {a : Γ(G.left, V)} {χ : X} (ha : IsWt i V a χ) :
    (snd (splitTorus S X) G).left ⁻¹ᵁ G.left.basicOpen a ≤
      ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ G.left.basicOpen a := by
  let U := (snd (splitTorus S X) G).left ⁻¹ᵁ G.left.basicOpen a
  let c : Over.mk (U.ι ≫ (splitTorus S X ⊗ G).hom) ⟶ splitTorus S X ⊗ G := Over.homMk U.ι rfl
  have h : ⊤ ≤ (c ≫ snd _ _).left ⁻¹ᵁ G.left.basicOpen a := fun y _ => y.2
  have k := h.trans ((c ≫ snd _ _).left.preimage_mono (G.left.basicOpen_le a))
  have e := congrArg (Scheme.basicOpen _) (ha _ (c ≫ fst _ _) (c ≫ snd _ _) (top_le_act hV _ k) k)
  rw [← chV_val, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (Units.isUnit _), Scheme.basicOpen_appLE,
    Scheme.basicOpen_appLE] at e
  have h' := ((le_inf le_rfl (le_inf le_rfl h)).trans e.ge).trans inf_le_right
  rw [Category.assoc, ← MonObj.comp_mul] at h'
  exact fun y hy => h' (x := ⟨y, hy⟩) trivial
end GlobalTheory.InsepDescent
