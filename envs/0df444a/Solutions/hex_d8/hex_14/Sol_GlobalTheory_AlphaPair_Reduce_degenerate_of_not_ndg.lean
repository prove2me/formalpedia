-- Prove2me | solution 1 for GlobalTheory.AlphaPair.Reduce.degenerate_of_not_ndg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:19:18.680923+00:00
-- url     : https://prove2.me/submissions/ad1cf925-bf17-4260-acd7-573acf42e9a3

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_41.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DegenerateDirectionOfNotNondegenerate
import Theorems.hex_e4.hex_04.Thm_GlobalTheory_AlphaPair_Reduce_map_addDefect
import Theorems.hex_af.hex_23.Thm_GlobalTheory_AlphaPair_Reduce_map_cob
import Theorems.hex_4d.hex_4e.Thm_GlobalTheory_AlphaPair_Reduce_map_cubicalTermLinearAlongTangent
import Theorems.hex_ed.hex_57.Thm_GlobalTheory_AlphaPair_Reduce_map_map
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_AlphaPair_Reduce_exists_lift
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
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
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.Reduce
open Formalism.MainNotions.ModuliIntegralCharts.H1.FBMap
namespace GlobalTheory.AlphaPair.Reduce
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (d : ℕ) (Y : FBChart C V O d) (R₀ : Type) [CommRing R₀] (j : R₀ →+* V.RR) (F : Fin d → PS R₀ 2 d) (ph2 : PS R₀ 3 d), (∀ i, MvPowerSeries.constantCoeff (F i) = 0) → (∀ i, Y.B.G.F i = MvPowerSeries.map (V.RR.subtype.comp j) (F i)) → Y.B.ph2 = MvPowerSeries.map (V.RR.subtype.comp j) ph2 → ∀ (Ω : Type) [Field Ω] (ρ : V.RR →+* Ω), (∀ x : V.RR, ρ x = 0 ↔ V.MM (x : C)) → ¬ NDG Y → Degenerate V.l (fun i => MvPowerSeries.map (ρ.comp j) (F i)) (MvPowerSeries.map (ρ.comp j) ph2) := by
  intro C _ _ V O _ _ d Y R₀ _ j F ph2 hF0 hF hph Ω _ ρ hρ hN
  unfold NDG at hN
  push Not at hN
  obtain ⟨ga, hcv, ⟨i₀, hi₀⟩, hadd, b, hb, hcob⟩ := hN
  have hlift : ∀ i, ∃ g : PowerSeries V.RR, PowerSeries.map V.RR.subtype g = ga i := fun i =>
    ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n (ga i), (hcv i).2 n⟩, by ext n; simp⟩
  choose g hg using hlift
  obtain ⟨bR, rfl⟩ := exists_lift V b hb
  obtain rfl : ga = fun i => PowerSeries.map V.RR.subtype (g i) := funext fun i => (hg i).symm
  have hg0 : ∀ i, PowerSeries.constantCoeff (g i) = 0 := fun i => by
    have := (hcv i).1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    exact Subtype.ext this
  have hFR : Y.B.G.F = fun i => MvPowerSeries.map V.RR.subtype (MvPowerSeries.map j (F i)) :=
    funext fun i => by rw [hF i, map_map]
  have hFR0 : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.map j (F i)) = 0 := fun i => by
    rw [MvPowerSeries.constantCoeff_map, hF0 i, map_zero]
  rw [map_map] at hph
  simp only [map_map]
  refine ⟨fun i => PowerSeries.map ρ (g i), fun i => ?_, ⟨i₀, ?_⟩, fun i mu h0 h1 => ?_,
    MvPowerSeries.map ρ bR, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0 i, map_zero]
  · rw [PowerSeries.coeff_map] at hi₀ ⊢
    exact fun h => hi₀ ((hρ _).1 h)
  · have h : V.MM (MvPowerSeries.coeff mu (addDefect Y.B.G.F (fun i => PowerSeries.map V.RR.subtype (g i)) i)) :=
      hadd i mu h0 h1
    rw [hFR, ← map_addDefect V.RR.subtype _ g hg0 i, MvPowerSeries.coeff_map] at h
    change MvPowerSeries.coeff mu (addDefect (fun i => MvPowerSeries.map ρ (MvPowerSeries.map j (F i)))
      (fun i => PowerSeries.map ρ (g i)) i) = 0
    rw [← map_addDefect ρ _ g hg0 i, MvPowerSeries.coeff_map]
    exact (hρ _).2 h
  · change _ = cob (fun i => MvPowerSeries.map ρ (MvPowerSeries.map j (F i))) (MvPowerSeries.map ρ bR)
    simp only [PowerSeries.coeff_map]
    rw [← map_cob ρ _ hFR0, ← map_cubicalTermLinearAlongTangent, ← sub_eq_zero, ← map_sub]
    ext mu
    have h : V.MM (MvPowerSeries.coeff mu (c2 Y.B.ph2 (fun i => PowerSeries.coeff 1
        (PowerSeries.map V.RR.subtype (g i))) - cob Y.B.G.F (MvPowerSeries.map V.RR.subtype bR))) := hcob mu
    simp only [PowerSeries.coeff_map] at h
    rw [hFR, hph, ← map_cob V.RR.subtype _ hFR0, ← map_cubicalTermLinearAlongTangent, ← map_sub, MvPowerSeries.coeff_map] at h
    rw [MvPowerSeries.coeff_map, map_zero]
    exact (hρ _).2 h
end GlobalTheory.AlphaPair.Reduce
