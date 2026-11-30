-- Prove2me | solution 1 for GlobalTheory.UnifObj.exists_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:55:47.499298+00:00
-- url     : https://prove2.me/submissions/77a67b4a-f9dd-4f40-baf9-2d5cb806d0f9

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_40.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_InversionStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfProper
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_e8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsObjOfUniformisedTripleComplex
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_UnifObj_unitOn_map
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_UnifObj_exists_smul_eq
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_HeckePoint_exists_of_torsion
import Theorems.hex_6a.hex_33.Thm_GlobalTheory_HeckePoint_toUnit_comp_injective
import Theorems.hex_dd.hex_57.Thm_GlobalTheory_LieExt_detCond_extend
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix nonZeroDivisors
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
open GlobalTheory GlobalTheory.UnifObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.UnifObj
theorem _root_.solution (hL : Out.Laws) {D : Datum H} {l : Level H} (hA : l.A = 1) {B k : Type} [CommRing B] [Field k]
    [IsAlgClosed k] [CharZero k] (b : Base l B) (σ : B →+* k) (t : SAB H (Sp k)) {g : ℕ} (hp : IsProper t.G.hom)
    (hg : SmoothOfRelativeDimension g t.G.hom) (ha : Out.RelAmple t.G t.PP.L) (hk : Out.KTriv t.G t.PP.L)
    (hdet : DetCond D t.act (𝟙 (Sp k)) (σ b.ρ))
    (I : TateIso D k (𝟙_ (Over (Sp k)) ⟶ t.G) (fun a x => x ≫ t.act.act a)
      (fun n x y c => Out.WeilIs t.G t.PP.L n x y (unitOn c))) :
    ∃ (o : Obj D l b (spMap σ)) (m : SABMap t o.t (𝟙 _)),
      ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
        (I.ev l.M a).left ≫ m.φ = (o.eta a).left := by
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨u, hu, π, hπ, huπ⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 l.coprime)
  have hη : ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
      I.ev l.M (π • a) = I.ev l.M a := fun a h => by
    conv_rhs => rw [← one_smul (𝓞 E) a, ← huπ, add_smul, I.add,
      (I.ker _ hM _).2 (exists_smul_eq l.prod hu h), _root_.one_mul]
  have := t.semi.smooth
  refine ⟨{ t := t
            proper := hp
            ample := ha
            ktriv := hk
            eta := fun a => I.ev l.M (π • a)
            eta_add := fun a c => by rw [smul_add, I.add]
            eta_ker := fun a h => (I.ker _ hM _).2 (exists_smul_eq ((mul_comm _ _).trans l.prod) hπ h)
            etaA := fun _ => 1
            etaA_add := fun _ _ => (_root_.mul_one _).symm
            etaA_ker := fun _ => rfl
            geom := fun K _ _ x β hx => ?_ }, LevelTwist.sabMapId t, fun a h => ?_⟩
  · obtain ⟨φ, rfl⟩ : ∃ φ : k →+* K, x = spMap φ := ⟨(Spec.preimage x).hom, (Spec.map_preimage x).symm⟩
    obtain rfl : φ.comp σ = β :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective ((Spec.map_comp _ _).trans hx))
    have : CharZero K := charZero_of_injective_ringHom φ.injective
    let J : TateIso D K (Over.mk (spMap φ) ⟶ t.G) (fun a x => x ≫ t.act.act a)
        (fun n x y c => Out.WeilIs t.G t.PP.L n x y (unitOn c)) :=
      tateExtend φ I (MonoidHom.mk' (fun z => toUnit (Over.mk (spMap φ)) ≫ z) fun _ _ => MonObj.comp_mul _ _ _)
        (HeckePoint.toUnit_comp_injective _ _)
        (fun n hn y hy => HeckePoint.exists_of_torsion hL.mulN (HeckePoint.polOf t hp ha hk hg) _
          (Nat.cast_ne_zero.2 hn.ne') (Nat.cast_ne_zero.2 hn.ne') y hy)
        (fun a z => (Category.assoc (toUnit _) z _).symm) (fun n y z c h => by
          have := CommPairing.weilIs_pull hL.globalFns (HeckePoint.isAbelianScheme_of_proper t hp) t.PP.isLB
            (toUnit (Over.mk (spMap φ))) h
          rw [Over.toUnit_left] at this
          rw [← unitOn_map]
          exact this)
    refine ⟨LieExt.detCond_extend D φ t.G t.act hdet, J, ?_, fun a => ?_, fun a h => ?_⟩
    · have h₁ := J.ζ_prim _ l.A_pos
      have h₂ := b.ζ_prim
      rw [hA, IsPrimitiveRoot.one_right_iff] at h₁ h₂
      rw [hA, h₁, h₂, map_one, Units.val_one]
    · rw [hA, MonObj.comp_one]
      exact ((J.ker 1 one_pos a).2 ⟨a, (one_smul _ _).symm⟩).symm
    · exact congrArg (toUnit (Over.mk (spMap φ)) ≫ ·) (hη a h)
  · exact (Category.comp_id _).trans (congrArg (fun q => q.left) (hη a h).symm)
end GlobalTheory.UnifObj
