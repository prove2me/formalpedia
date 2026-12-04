-- Prove2me | solution 1 for GlobalTheory.SymFrame.phi_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:42:24.103941+00:00
-- url     : https://prove2.me/submissions/c32ef3e8-f77f-449f-90d1-5fcd19804d6b

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_66.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FamEqOfCoefEq
import Definitions.hex_a6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalOfIsTwistPull
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_5f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphismStatement
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.SymFrame
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.SymFrame
theorem _root_.solution {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F] (hG : GlobalFnsSt) {k : ℕ}
    (p : QkPt D F k) (w : Frm D F k p.g.b) (hw : w.IsGen) {s t : Fam D F k} (h : PhiRel D F k p w s t) (α β : D.X)
    (e : α + p.y = β) (x : TF (R := R) F ⟶ D.P.A) (z : (TF (R := R) F).left) {J} (hJ : Good D.P.L z J) :
    sval (t.s β) (lift (𝟙 _) x).left z J = sval (s.s α) (lift (𝟙 _) (x * p.g.b)).left z J *
      (cubN (th D z J) k (cP D _ α) p.g.b x * (th D z J (cP D _ α) x p.g.b)⁻¹ *
        (val (p.g.s α) (𝟙 _) z J * val w (𝟙 _) z J)).val := by
  have H := (phiRel_iff hG p w hw s t).1 h α β e _ (lift (𝟙 _) x) z J hJ
  have a : lift (𝟙 (TF (R := R) F)) x ≫ DegPre.trPt D F p.g.b = lift (𝟙 _) (x * p.g.b) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tr_fst, lift_fst, lift_fst]
    · rw [Category.assoc, lift_snd]
      refine (congrArg _ (tr_pr D F p.g.b)).trans ?_
      rw [MonObj.comp_mul, lift_fst_assoc, lift_snd, Category.id_comp]
  rw [a, uVal, lift_fst_assoc, lift_snd, lift_fst, Category.id_comp, val_mul hJ] at H
  exact H
end GlobalTheory.SymFrame
