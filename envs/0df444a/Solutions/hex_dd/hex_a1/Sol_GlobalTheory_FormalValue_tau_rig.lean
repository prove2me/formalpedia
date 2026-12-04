-- Prove2me | solution 1 for GlobalTheory.FormalValue.tau_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:10.48715+00:00
-- url     : https://prove2.me/submissions/56b0cd6f-ae05-4959-8dce-312a817c7451

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_FormalValue_toStkA_map_valR
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_FormalValue_fstG_mono
import Theorems.hex_33.hex_2a.Thm_GlobalTheory_FormalValue_HasCoords_top_le_chart
import Theorems.hex_e8.hex_6c.Thm_GlobalTheory_FormalValue_HasCoords_toStkA_wVal
import Theorems.hex_9a.hex_a5.Thm_GlobalTheory_FormalValue_eq_of_forall_mk_eq
import Theorems.hex_c8.hex_42.Thm_GlobalTheory_FormalValue_isTau_tau
import Theorems.hex_36.hex_be.Thm_GlobalTheory_UnitValue_eSec_fGl
import Theorems.hex_60.hex_42.Thm_GlobalTheory_ne_top_of_isHausdorff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
variable {J : Ideal S} [IsLocalRing S] [IsAdicComplete J S] {jL jL' : U.LG.L.ι} {jM jM' : D.toPre.P.L.ι}
namespace GlobalTheory.FormalValue
theorem _root_.solution (h : IsFormalPt U J g (s ≫ eSec G)) (hb : basePt g = s ≫ eSec D.toPre.P.A)
    (hL : ⊤ ≤ (s ≫ eSec G) ⁻¹ᵁ U.LG.L.U jL) (hM : ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM) :
    (tau U J (s ≫ eSec G) jL jM).val *
        valR s ((D.toPre.P.L.pull (eSec D.toPre.P.A)).U (fun _ => jM)) (D.toPre.rig.s (fun _ => jM)).val =
      valR s ((U.LG.L.pull (eSec G)).U (fun _ => jL)) (U.LG.rig.s (fun _ => jL)).val := by
  refine eq_of_forall_mk_eq J fun e => ?_
  have := isLocalRing_quotient_pow (ne_top_of_isHausdorff J) e
  have := fstG_mono (I := I) (G := G) e
  obtain ⟨y, hy⟩ := h e
  set z := cpt (S ⧸ J ^ (e + 1))
  let r : Sp (S ⧸ J ^ (e + 1)) ⟶ Sp (R ⧸ I ^ (e + 1)) := y ≫ pullback.snd G.hom (thick R I e)
  let u : Sp (R ⧸ I ^ (e + 1)) ⟶ (thickObj R I e G).left := eSec (thickObj R I e G)
  have hr : r ≫ thick R I e = thick S J e ≫ s := by
    have e₁ : pullback.snd G.hom (thick R I e) ≫ thick R I e = (fstG I e G).left ≫ G.hom := pullback.condition.symm
    have e₂ : eSec G ≫ G.hom = 𝟙 _ := Over.w η[G]
    rw [Category.assoc, e₁, ← Category.assoc, hy.1, Category.assoc, Category.assoc]
    exact congrArg (thick S J e ≫ ·) ((congrArg (s ≫ ·) e₂).trans (Category.comp_id _))
  have hu : r ≫ u = y := by
    rw [← cancel_mono (fstG I e G).left, hy.1, Category.assoc]
    exact (congrArg (r ≫ ·) (UnitValue.eSec_fGl (G := G) e)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eSec G) hr).trans (Category.assoc _ _ _)))
  have gM : ⊤ ≤ s ⁻¹ᵁ (D.toPre.P.L.pull (eSec D.toPre.P.A)).U (fun _ => jM) := fun p hp =>
    mem_pull.2 ((congrArg (fun q => q p ∈ D.toPre.P.L.U jM) hb).mp (hM hp))
  have gL : ⊤ ≤ s ⁻¹ᵁ (U.LG.L.pull (eSec G)).U (fun _ => jL) := fun p hp => mem_pull.2 (hL hp)
  have m₁ : r z ∈ u ⁻¹ᵁ ((D.toPre.P.L.pull (pGl U e)).U (fun _ => jM) ⊓ (U.LG.L.pull (fGl I G e)).U (fun _ => jL)) :=
    (congrArg (fun q => q z ∈ (D.toPre.P.L.pull (pGl U e)).U (fun _ => jM) ⊓
      (U.LG.L.pull (fGl I G e)).U (fun _ => jL)) hu).mpr (hy.top_le_chart hL hM trivial)
  have m₂ : r z ∈ thick R I e ⁻¹ᵁ (U.LG.L.pull (eSec G)).U (fun _ => jL) :=
    (congrArg (fun q => q z ∈ (U.LG.L.pull (eSec G)).U (fun _ => jL)) hr).mpr (top_le_comp gL _ trivial)
  have m₃ : r z ∈ thick R I e ⁻¹ᵁ (D.toPre.P.L.pull (eSec D.toPre.P.A)).U (fun _ => jM) :=
    (congrArg (fun q => q z ∈ (D.toPre.P.L.pull (eSec D.toPre.P.A)).U (fun _ => jM)) hr).mpr
      (top_le_comp gM _ trivial)
  have hz : r z ∈ (u ⁻¹ᵁ ((D.toPre.P.L.pull (pGl U e)).U (fun _ => jM) ⊓
      (U.LG.L.pull (fGl I G e)).U (fun _ => jL))) ⊓ thick R I e ⁻¹ᵁ (U.LG.L.pull (eSec G)).U (fun _ => jL) ⊓
      thick R I e ⁻¹ᵁ (D.toPre.P.L.pull (eSec D.toPre.P.A)).U (fun _ => jM) := ⟨⟨m₁, m₂⟩, m₃⟩
  have W := congrArg (gm r z _) (U.w_rig e (fun _ => jM, fun _ => jL) _
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
  have W' : wv U e (r ≫ u) z jM jL * gm (r ≫ thick R I e) z _ (U.LG.rig.s (fun _ => jL)) =
      gm (r ≫ thick R I e) z _ (D.toPre.rig.s (fun _ => jM)) :=
    ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((gm_res r z _ hz _).trans (gm_pull r u z _ m₁ _))
      ((gm_res r z _ hz _).trans (gm_pull r _ z _ m₂ _)))).symm.trans
      (W.trans ((gm_res r z _ hz _).trans (gm_pull r _ z _ m₃ _)))
  rw [hu, hr] at W'
  have t := congrArg (toStkA z) (isTau_tau h hL hM e y hy.1)
  rw [map_mul, map_one, hy.toStkA_wVal hL hM] at t
  apply toStkA_injective
  rw [map_mul, map_mul, toStkA_map_valR _ _ _ _ gM, toStkA_map_valR _ _ _ _ gL,
    gs_unit _ _ ((D.toPre.P.L.pull (eSec D.toPre.P.A)).U (fun _ => jM)) (top_le_comp gM _ trivial),
    gs_unit _ _ ((U.LG.L.pull (eSec G)).U (fun _ => jL)) (top_le_comp gL _ trivial),
    Units.eq_inv_of_mul_eq_one_right t, ← Units.val_mul]
  exact congrArg Units.val (inv_mul_eq_iff_eq_mul.2 W'.symm)
end GlobalTheory.FormalValue
