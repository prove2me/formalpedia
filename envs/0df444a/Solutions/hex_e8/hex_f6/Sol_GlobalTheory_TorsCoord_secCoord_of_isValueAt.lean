-- Prove2me | solution 1 for GlobalTheory.TorsCoord.secCoord_of_isValueAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:35:53.060557+00:00
-- url     : https://prove2.me/submissions/4d743285-ed23-46c3-9609-0ebbd58391f1

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionCoordsThetaTimesRoots
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_11.hex_65.Thm_GlobalTheory_EmbPull_mem_wchart_of_eq
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_70.hex_a0.Thm_GlobalTheory_SegreCoord_secCoord_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TorsCoord
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.TorsCoord
theorem _root_.solution {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {R : Type} [CommRing R]
    {x : Sp R ⟶ S} {I : Type} {t : I → LB.Sec (LPow A L k (Over.mk x))} {w : Over.mk x ⟶ A}
    {τ : LB.Gen (LB.LinComb L (Y := (Over.mk x).left) (K := Fin 1) (fun _ => w.left) (fun _ => k))} (hτ : τ.IsGen)
    {v : I → R} (H : ∀ a, IsValueAt A L k (t a) w τ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (v a))) :
    SecCoord _ t (lift (𝟙 (Over.mk x)) w).left v := by
  have e : (lift (𝟙 (Over.mk x)) w).left ≫ (snd (Over.mk x) A).left = w.left := by rw [← Over.comp_left, lift_snd]
  have mem : ∀ (y : Sp R) j, (lift (𝟙 (Over.mk x)) w).left y ∈ (LPow A L k (Over.mk x)).U j →
      y ∈ LB.wchart L (fun _ : Fin 1 => w.left) j :=
    EmbPull.mem_wchart_of_eq (φ := fun _ : Fin 1 => (snd (Over.mk x) A).left) _ (fun _ => e)
  have le : ∀ j : PUnit → Fin 1 → L.ι, ((LPow A L k (Over.mk x)).pull (lift (𝟙 (Over.mk x)) w).left).U j ≤
      LB.wchart L (fun _ : Fin 1 => w.left) (j PUnit.unit) := fun j y hy => mem y _ (mem_pull.1 hy)
  refine SegreCoord.secCoord_mk (fun j => resG (Sp R) (le j) (τ.s (j PUnit.unit)).val)
    (fun y j => gs (𝟙 (Sp R)) y (LB.wchart L (fun _ : Fin 1 => w.left) j) (τ.s j).val)
    (fun j y hy => gs_res _ y (le j) hy _) (fun y j hy => ?_) (fun y j j' hy hy' => ?_) (fun y j i hy => ?_)
  · exact (congrArg IsUnit (gs_unit (𝟙 (Sp R)) y _ (mem y j hy) _)).mpr (Units.isUnit _)
  · have q := gen_trans hτ (𝟙 (Sp R)) y (mem y j hy) (mem y j' hy')
    refine (gs_unit (𝟙 (Sp R)) y _ (mem y j hy) _).trans ((congrArg Units.val q).trans ((Units.val_mul _ _).trans
      (congrArg₂ (· * ·) (congrArg Units.val ?_) (gs_unit (𝟙 (Sp R)) y _ (mem y j' hy') _).symm)))
    refine Eq.trans ?_ (gm_linComb L (fun _ : Fin 1 => (snd (Over.mk x) A).left) (fun _ => k) _ y j j' hy hy').symm
    unfold trF
    simp only [e]
    exact Finset.prod_congr rfl fun i _ => by rw [Category.id_comp (X := Sp R) w.left]
  · have hz := mem y j hy
    have q := ((gs_res (𝟙 (Sp R)) y (val_le A L w j) hz _).trans (gs_pull (𝟙 (Sp R)) (ptSecT A w).left y
      (LB.wchart L (fun _ : Fin 1 => (snd (Over.mk x) A).left) j) (val_le A L w j hz) ((t i).f j))).symm.trans
      ((congrArg (gs (𝟙 (Sp R)) y _) (H i j)).trans ((gs_mul (𝟙 (Sp R)) y _ hz _ _).trans
      (congrArg (· * _) ((gs_res (𝟙 (Sp R)) y le_top hz _).trans (SegreCoord.ev_eq y _).symm))))
    exact (congrArg (fun f : Sp R ⟶ _ => gs f y (LB.wchart L (fun _ : Fin 1 => (snd (Over.mk x) A).left) j)
      ((t i).f j)) (Category.id_comp _)).symm.trans q
end GlobalTheory.TorsCoord
