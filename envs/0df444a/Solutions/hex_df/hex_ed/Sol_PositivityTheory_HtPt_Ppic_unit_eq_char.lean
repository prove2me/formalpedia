-- Prove2me | solution 1 for PositivityTheory.HtPt.Ppic.unit_eq_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:23:06.513021+00:00
-- url     : https://prove2.me/submissions/6f4389b2-8c60-4bb8-8812-e28f4845fdbd

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_15.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicWeight
import Theorems.hex_13.hex_78.Thm_PositivityTheory_HtPt_Ppic_unit_prod_eq_one
import Theorems.hex_b1.hex_db.Thm_PositivityTheory_HtPt_Ppic_appTop_chV
import Theorems.hex_fb.hex_19.Thm_PositivityTheory_HtPt_Ppic_chV_one
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_49.hex_6f.Thm_GlobalTheory_PrimitiveUnitProduct_appTop_comp_apply
import Theorems.hex_60.hex_26.Thm_GlobalTheory_SplitTorus_charUnit_val
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_4a.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_appTop_comp_apply
import Theorems.hex_e0.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_over_appTop_comp
import Theorems.hex_1c.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_torus_units
import Theorems.hex_55.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_charUnit_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ppic
open GlobalTheory.UU ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
namespace PositivityTheory.HtPt.Ppic
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {X : Type} [AddCommGroup X] [TwoUniqueSums X]
    {G : Over (Sp K)} [GeometricallyIntegral (splitTorus (Sp K) X ⊗ G).hom] (b : 𝟙_ (Over (Sp K)) ⟶ G)
    (ρ : Γ((splitTorus (Sp K) X ⊗ G).left, ⊤)ˣ)
    (h : (lift (1 : G ⟶ splitTorus (Sp K) X) (𝟙 G)).left.appTop.hom ρ.val = 1) :
    ∃ χ : X, ρ = chV (fst (splitTorus (Sp K) X) G) χ := by
  let T := splitTorus (Sp K) X
  obtain ⟨c, χ, -, hc⟩ := torus_units K X (ρ.isUnit.map (lift (𝟙 T) (toUnit T ≫ b)).left.appTop.hom)
  have hχ : chi (S := Sp K) X χ = (chV (𝟙 T) χ).val := by
    rw [chV_val, Over.id_left, Scheme.Hom.id_appTop, GlobalTheory.SplitTorus.charUnit_val]
    rfl
  rw [hχ] at hc
  have c1 : T.hom.appTop.hom c = 1 := by
    have e := congrArg (1 : T ⟶ T).left.appTop.hom hc
    have q : (1 : T ⟶ T) ≫ lift (𝟙 T) (toUnit T ≫ b) = (toUnit T ≫ b) ≫ lift (1 : G ⟶ T) (𝟙 G) := by
      rw [comp_lift, comp_lift, Category.comp_id, Category.comp_id, MonObj.comp_one, ← Category.assoc,
        toUnit_unique (_ ≫ toUnit T) (toUnit T)]
    rw [over_appTop_comp, q, ← over_appTop_comp, h, map_one, map_mul, appTop_chV, Category.comp_id, chV_one,
      Units.val_one, _root_.mul_one, ← appTop_comp_apply, Over.w] at e
    exact e.symm
  rw [c1, _root_.one_mul] at hc
  refine ⟨χ, mul_inv_eq_one.1 (Units.ext ?_)⟩
  have inv : ∀ {W : Over (Sp K)} (p : W ⟶ T ⊗ G), p.left.appTop.hom ρ.val = (chV (p ≫ fst T G) χ).val →
      p.left.appTop.hom (ρ * (chV (fst T G) χ)⁻¹).val = 1 := fun p hp => by
    rw [Units.val_mul, map_mul, hp, ← appTop_chV, ← map_mul, Units.mul_inv, map_one]
  refine unit_prod_eq_one η[T] b _ (Units.isUnit _) (inv _ ?_) (inv _ ?_)
  · rw [lift_fst]
    exact hc
  · rw [lift_fst, ← Hom.one_def, chV_one]
    exact h
end PositivityTheory.HtPt.Ppic
