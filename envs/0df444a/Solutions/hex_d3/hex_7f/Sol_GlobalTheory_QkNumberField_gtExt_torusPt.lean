-- Prove2me | solution 1 for GlobalTheory.QkNumberField.gtExt_torusPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:21:23.923782+00:00
-- url     : https://prove2.me/submissions/060cca62-12a1-4383-ad8a-0655c6db6635

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_75.hex_00.Thm_GlobalTheory_TorusExt_exists_good_chart
import Theorems.hex_05.hex_ef.Thm_GlobalTheory_TorusExt_gtExt_b
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_TorusExt_gt_ext_val_at
import Theorems.hex_34.hex_e5.Thm_GlobalTheory_TorusExt_torusPt_b
import Theorems.hex_31.hex_06.Thm_GlobalTheory_TorusExt_torusPt_val
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' F'' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] [Field F''] [Algebra (FractionRing R) F'']
namespace GlobalTheory.QkNumberField
theorem _root_.solution (f : F →+* F') (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
    (t : Multiplicative D.X →* Fˣ) : gtExt D f hf (torusPt D F (Additive.ofMul t)) =
      torusPt D F' (Additive.ofMul ((Units.map f.toMonoidHom).comp t)) := by
  obtain ⟨y, J, hJ⟩ := exists_good_chart D F
  have hJ₁ : ∀ ψ : Sp F ⟶ D.P.A.left, ⊤ ≤ ψ ⁻¹ᵁ D.P.L.U (J ψ) := fun ψ z _ => pt_eq (R := R) y z ▸ hJ ψ
  obtain ⟨J', hg, hJ'⟩ := exists_gauge f D.P.isLB hJ₁
  let y' : Sp F' := IsLocalRing.closedPoint F'
  have hJ₂ : Good D.P.L (Z := (TF (R := R) F').left) y' J' := fun ψ => hg ψ trivial
  refine gt_ext_val_at (by rw [gtExt_b, torusPt_b, torusPt_b, MonObj.comp_one]) hJ₂ fun χ => Units.ext ?_
  refine (val_eq_vF hg _ _ y').trans (Eq.trans ?_ (congrArg Units.val (torusPt_val _ χ hJ₂)).symm)
  refine congrArg (stalkConst y') ((vF_gtExt f hf hJ₁ hg hJ' _ χ).trans (congrArg f ?_))
  exact (stalkConst y).injective ((val_eq_vF hJ₁ _ _ y).symm.trans (congrArg Units.val (torusPt_val t χ hJ)))
end GlobalTheory.QkNumberField
