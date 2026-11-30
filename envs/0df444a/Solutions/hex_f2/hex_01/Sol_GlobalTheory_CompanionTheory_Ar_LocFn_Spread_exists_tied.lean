-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Spread.exists_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:49.937156+00:00
-- url     : https://prove2.me/submissions/99dbf206-ecf7-4b8a-aee9-c5a8551ad694

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_51.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_one_left_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5f.hex_fa.Thm_GlobalTheory_Frames_ChgBC_spMap_comp_ring
import Theorems.hex_c9.hex_ce.Thm_GlobalTheory_Frames_ChgBC_spMap_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_5e.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_IsGrpPullback_one_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Spread
theorem _root_.solution (Y : Model Xo c β) {B : Type} [CommRing B] (y : Sp B ⟶ Xo.XF c)
    (v' : Sp (DualNumber B) ⟶ Y.t.G.left)
    (hv : v' ≫ Y.t.G.hom = spMap (algebraMap B (DualNumber B)) ≫ y ≫ Y.j)
    (h0 : spMap (TrivSqZeroExt.fstHom B B B).toRingHom ≫ v' = y ≫ Y.j ≫ η[Y.t.G].left) :
    ∃ V, Tied Y y V v' ∧ Formalism.L2.Pj.IsTanAt (y ≫ pullback.fst _ _) V := by
  have hp : IsPullback Y.m0.toSABMap.φ Y.oF.t.G.hom Xo.univ.t.G.hom (pullback.fst _ _) := Y.m0.cart.1
  have hq : IsPullback Y.m.φ Y.oF.t.G.hom Y.t.G.hom Y.j := Y.m.cart.1
  have hv2 : v' ≫ Y.t.G.hom = (spMap (algebraMap B (DualNumber B)) ≫ y) ≫ Y.j := by
    rw [Category.assoc]; exact hv
  let u := hq.lift v' (spMap (algebraMap B (DualNumber B)) ≫ y) hv2
  have hu1 : u ≫ Y.m.φ = v' := hq.lift_fst _ _ _
  have hu2 : u ≫ Y.oF.t.G.hom = spMap (algebraMap B (DualNumber B)) ≫ y := hq.lift_snd _ _ _
  have e1 : η[Y.oF.t.G].left ≫ Y.m.φ = Y.j ≫ η[Y.t.G].left :=
    Out.PullGtPf.IsGrpPullback.one_left Y.m.cart
  have e2 : η[Y.oF.t.G].left ≫ Y.m0.toSABMap.φ = pullback.fst _ _ ≫ η[Xo.univ.t.G].left :=
    Out.PullGtPf.IsGrpPullback.one_left Y.m0.cart
  have e3 : η[Y.oF.t.G].left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w η[Y.oF.t.G]
  have hsec : spMap (TrivSqZeroExt.fstHom B B B).toRingHom ≫ spMap (algebraMap B (DualNumber B)) = 𝟙 _ := by
    have e : (TrivSqZeroExt.fstHom B B B).toRingHom.comp (algebraMap B (DualNumber B)) = RingHom.id B :=
      RingHom.ext fun a => by simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [GlobalTheory.Frames.ChgBC.spMap_comp_ring, e, GlobalTheory.Frames.ChgBC.spMap_id]
  have u0 : spMap (TrivSqZeroExt.fstHom B B B).toRingHom ≫ u = y ≫ η[Y.oF.t.G].left := by
    refine hq.hom_ext ?_ ?_
    · rw [Category.assoc, hu1, h0, Category.assoc, e1]
    · rw [Category.assoc, hu2, ← Category.assoc, hsec, Category.id_comp, Category.assoc, e3]
      exact (Category.comp_id y).symm
  refine ⟨u ≫ Y.m0.toSABMap.φ, ⟨u, hu2, rfl, hu1⟩, ?_, ?_⟩
  · rw [Category.assoc, hp.w, ← Category.assoc, hu2, Category.assoc]
  · rw [← Category.assoc, u0, Category.assoc, e2, one_left_eq, Category.assoc]
end GlobalTheory.CompanionTheory.Ar.LocFn.Spread
