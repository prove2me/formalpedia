-- Prove2me | solution 1 for GlobalTheory.IdentifiedValues.exists_geoIso_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:30.075509+00:00
-- url     : https://prove2.me/submissions/054ed67b-382f-481a-b7cc-249aaf46829a

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_67.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullback
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitGeneratingSectionPullbackField
import Definitions.hex_d4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricValuesIsoOfIdentificationDvr
import Theorems.hex_12.hex_c2.Thm_GlobalTheory_IdentifiedValues_rel_invIso
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_IdentifiedValues_exists_iso_inv
import Theorems.hex_69.hex_95.Thm_GlobalTheory_IdentifiedValues_exists_iso_om
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_f3.hex_0f.Thm_GlobalTheory_TorusExt_stalkUnits_val
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.IdentifiedValues
open GlobalTheory.TorusExt GlobalTheory.ArcPull GlobalTheory.ArcTransport GlobalTheory.ValuesPullIso
open GlobalTheory.PsiEvenPull (proj)
open ReciprocityTheory.ChartRestriction.G.DVR (cP)
namespace GlobalTheory.IdentifiedValues
theorem _root_.solution : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D D' : DegPre V) (e : IsPullDeg (RingHom.id V) D D') (F : Type) [Field F] [Algebra (FractionRing V) F] (N N' : NumD F) (ν : NumOf D F N) (ν' : NumOf D' F N'), ∃ J : NumD.Iso N N', GeoIso ν ν' J.toIso ∧ ∀ (k : ℕ) (p : QkPt D F k) (p' : QkPt D' F k) (q : N.QT k) (q' : N'.QT k), ν.QPt p q → ν'.QPt p' q' → GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition.Carries e p p' → q'.1.1.toAdd = J.e q.1.1.toAdd ∧ J.Rel q.1.2 q'.1.2 := by
  intro hL V _ _ _ D D' e F _ _ N N' ν ν'
  let z : Sp F := IsLocalRing.closedPoint F
  have hF : ArcPull.Compat (RingHom.id V) F := fun _ => rfl
  obtain ⟨I, hX, hA, hh, hR⟩ := exists_iso_om e hL.globalFns (RingHom.Flat.id V) hF ν ν' z
  refine ⟨invIso I, ?_, fun k p p' q q' hq hq' hC => ⟨?_, rel_invIso I (hR _ _ _ _ hq.2 hq'.2 ?_)⟩⟩
  · have gp := pull_grp e
    haveI : IsMonHom (Iso.refl D.P.A).hom := inferInstanceAs (IsMonHom (𝟙 D.P.A))
    obtain ⟨Ψ, -, hΨ⟩ := grpPullback_iso
      ((isGrpPullback_of_iso (Iso.refl D.P.A)).congr (Spec.map_id _).symm rfl) gp
    replace hΨ : Ψ.hom.left ≫ proj e = 𝟙 _ := hΨ
    have hp : ∀ x, (ν'.eA (I.φ.symm x)).left ≫ proj e = (ν.eA x).left := fun x => by
      rw [← hA, MulEquiv.apply_symm_apply]
    have hx : ∀ x, ν.eA x ≫ Ψ.hom = ν'.eA (I.φ.symm x) := fun x =>
      Over.OverMorphism.ext (gp.1.hom_ext (by
        rw [Over.comp_left, Category.assoc]
        exact ((congrArg (_ ≫ ·) hΨ).trans (Category.comp_id _)).trans (hp x).symm) (by rw [Over.w, Over.w]))
    have hl : ∀ x, lift (𝟙 _) (ν.eA x) ≫ (whiskerLeftIso (TF (R := V) F) Ψ).hom = lift (𝟙 _) (ν'.eA (I.φ.symm x)) :=
      fun x => by rw [whiskerLeftIso_hom, lift_whiskerLeft, hx]
    obtain ⟨w, hw, hv⟩ := exists_iso_inv e.w_gen (snd (TF (R := V) F) D.P.A).left
      ((whiskerLeftIso (TF (R := V) F) Ψ).hom ≫ snd (TF (R := V) F) D'.P.A).left (by
        rw [whiskerLeftIso_hom, whiskerLeft_snd, Over.comp_left, Category.assoc]
        exact (congrArg (_ ≫ ·) hΨ).trans (Category.comp_id _))
    have val : ∀ x, stalkConst z (valF (lift (𝟙 (TF (R := V) F)) (ν.eA x)).left _
        (w.s (fun _ => ν'.J (ν'.eA (I.φ.symm x)).left, fun _ => ν.J (ν.eA x).left)).val) =
        ((om e.w z ν.J ν'.J (ν'.eA (I.φ.symm x)).left)⁻¹).val := fun x => by
      have l₁ : (lift (𝟙 (TF (R := V) F)) (ν.eA x)).left ≫ (snd (TF (R := V) F) D.P.A).left = (ν.eA x).left := by
        rw [← Over.comp_left, lift_snd]
      have l₂ : (lift (𝟙 (TF (R := V) F)) (ν.eA x)).left ≫
          ((whiskerLeftIso (TF (R := V) F) Ψ).hom ≫ snd (TF (R := V) F) D'.P.A).left = (ν'.eA (I.φ.symm x)).left := by
        rw [← Over.comp_left, ← Category.assoc, hl, lift_snd]
      have m₁ : ((lift (𝟙 (TF (R := V) F)) (ν.eA x)).left ≫ (snd (TF (R := V) F) D.P.A).left) z ∈
        D.P.L.U (ν.J (ν.eA x).left) := by rw [l₁]; exact good ν z _
      have m₂ : ((lift (𝟙 (TF (R := V) F)) (ν.eA x)).left ≫
          ((whiskerLeftIso (TF (R := V) F) Ψ).hom ≫ snd (TF (R := V) F) D'.P.A).left) z ∈
        D'.P.L.U (ν'.J (ν'.eA (I.φ.symm x)).left) := by rw [l₂]; exact good ν' z _
      refine (toStk_valF (lift (𝟙 (TF (R := V) F)) (ν.eA x)).left
        ((D'.P.L.pull ((whiskerLeftIso (TF (R := V) F) Ψ).hom ≫ snd (TF (R := V) F) D'.P.A).left).U
          (fun _ => ν'.J (ν'.eA (I.φ.symm x)).left) ⊓
          (D.P.L.pull (snd (TF (R := V) F) D.P.A).left).U fun _ => ν.J (ν.eA x).left) z
        ⟨mem_pull.2 m₂, mem_pull.2 m₁⟩ _).trans ?_
      refine congrArg Units.val ((hv (Sp F) _ z _ _ m₁ m₂).trans ?_)
      rw [l₂, ← hp]
      rfl
    refine ⟨whiskerLeftIso _ Ψ, w, _, whiskerLeft_fst _ _, hw, hl, fun _ => rfl, fun x => (stalkConst z).injective ?_⟩
    refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) (stalkUnits_val _ _).symm (val 1)).trans
      (Eq.trans ?_ (val x).symm))
    rw [← Units.val_mul]
    refine congrArg Units.val ?_
    show stalkUnits z (I.h (I.φ.symm x))⁻¹ * _ = _
    rw [map_inv, hh, map_one I.φ.symm, mul_inv, inv_inv, mul_inv_cancel_right]
  · refine (I.e.eq_symm_apply.2 (ν.eX.injective ?_) :)
    rw [hX, hq'.1, hC.1, hq.1]
  · refine (isPullGtF_iff e hF _ _).2 fun χ => ?_
    have := hC.2 (e.xe.symm χ)
    rwa [AddEquiv.apply_symm_apply] at this
end GlobalTheory.IdentifiedValues
