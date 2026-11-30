-- Prove2me | solution 1 for GlobalTheory.TraitDataIntrinsic.dataAtTraits_of_traitData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:32:03.868912+00:00
-- url     : https://prove2.me/submissions/ed962067-2eb1-47fb-8b40-9e50d11f963d

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LocalFramePowerSections
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_96.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData
import Theorems.hex_8b.hex_ed.Thm_GlobalTheory_TraitDataIntrinsic_sp_sq
import Theorems.hex_33.hex_10.Thm_GlobalTheory_TraitDataIntrinsic_j_s
import Theorems.hex_54.hex_5f.Thm_GlobalTheory_TraitDataIntrinsic_exists_generic
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TraitDataIntrinsic_isProper_of_range
import Theorems.hex_fb.hex_44.Thm_GlobalTheory_TraitDataIntrinsic_arcDataAt_of_hasArcData
import Theorems.hex_d2.hex_32.Thm_GlobalTheory_TraitDataIntrinsic_exists_ext
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_ModelPoints_model_points_charts
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitDataIntrinsic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
namespace GlobalTheory.TraitDataIntrinsic
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (O' : Type) [CommRing O'] [IsDomain O'] (b : O →+* O') (a : ArcIn D l β O' b) (R₁ : Type) [CommRing R₁] [IsDomain R₁] (g : PowerSeries O' →+* R₁) (y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c), (∃ U : Y.X.Opens, (U : Set Y.X) = abLocus Y.t.G ∧ IsProper (Y.t.G.hom ∣_ U)) → Function.Injective (g.comp (PowerSeries.C (R := O'))) → g PowerSeries.X ≠ 0 → GlobalTheory.LN.TraitData Y a g y₁ → GlobalTheory.IndefiniteRowSideFullHecke.LocalFramePowerSections.DataAtTraits Xo a g y₁ := by
  intro E _ _ _ H D l Xo c O _ β Y O' _ _ b a R₁ _ _ g y₁ ⟨U, hU, hp⟩ hi hX h
  have h0 := h.1
  rw [j_s] at h0
  have : CharZero (FractionRing R₁) :=
    (RingHom.charZero_iff (Spec.preimage (y₁ ≫ pullback.snd _ _)).hom.injective).1 inferInstance
  refine ⟨RingHom.charZero (algebraMap R₁ (FractionRing R₁)), hi, hX, h0, fun W _ _ _ ρ κ hW => ?_⟩
  have hκ : ∀ x, κ (algebraMap R₁ _ x) = algebraMap W _ (ρ x) := RingHom.congr_fun hW.2
  have := hW.1.1
  obtain ⟨χ, hχ⟩ := exists_ext Y (r := (g.comp (PowerSeries.C (R := O'))).comp b)
    (h0.trans (by simp only [spMap_comp, Category.assoc])) ρ κ hκ
  obtain ⟨k₁, k₂⟩ := h.2 W hW.1 ρ κ hκ χ hχ
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · obtain ⟨W', _, _, _, io, hW', ioi, iof, hd⟩ := k₂ hu
    have hinj : Function.Injective ((algebraMap W' (FractionRing W')).comp io) := (IsFractionRing.injective W' _).comp ioi
    let jo : FractionRing W →+* FractionRing W' := IsFractionRing.lift hinj
    have hjo : ∀ x, jo (algebraMap W _ x) = algebraMap W' _ (io x) := IsFractionRing.lift_algebraMap hinj
    refine ⟨W', inferInstance, inferInstance, inferInstance, io, jo.comp κ, ioi, iof,
      ⟨hW', RingHom.ext fun x => (congrArg jo (hκ x)).trans (hjo _)⟩, ?_⟩
    rw [← Category.assoc]
    refine arcDataAt_of_hasArcData Y a _ _ ?_ hd
    rw [spMap_comp, Category.assoc, Category.assoc, hχ, ← Category.assoc, ← Category.assoc,
      sp_sq (f := algebraMap W (FractionRing W)) (g := jo) (f' := io) (g' := algebraMap W' (FractionRing W')) hjo]
  · obtain ⟨t, ⟨m⟩⟩ := (GlobalTheory.ModelPoints.model_points_charts E H D l Xo c O β Y).2.1 _ χ
    obtain ⟨t', m₁, -, m₂, -⟩ := exists_generic Y m ((Category.assoc _ _ _).trans hχ)
    rw [← Category.assoc]
    exact ⟨t, t', m₁, m₂, isProper_of_range m.cart.1 U (hU ▸ k₁ hu)⟩
end GlobalTheory.TraitDataIntrinsic
