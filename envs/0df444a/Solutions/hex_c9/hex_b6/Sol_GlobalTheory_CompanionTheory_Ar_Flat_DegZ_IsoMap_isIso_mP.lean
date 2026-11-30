-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap.isIso_mP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:07:07.299267+00:00
-- url     : https://prove2.me/submissions/fd7284d3-ef43-4830-8153-0f0e9e174c51

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_f8.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextChangeSecondFactor
import Definitions.hex_09.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenFirst
import Theorems.hex_c0.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_zp_pt
import Theorems.hex_b4.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_zp_zero
import Theorems.hex_fd.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_zp_comp1
import Theorems.hex_8b.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_zp_mP
import Theorems.hex_9f.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_map_ev2
import Theorems.hex_77.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_map_ev3
import Theorems.hex_0a.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_comp1__7e85aa6fc0ba
import Theorems.hex_7d.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_zp_add
import Theorems.hex_d6.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_zp_act
import Theorems.hex_87.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_add
import Theorems.hex_11.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_act
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
variable {f} {B : Germ.FB R d O} {C : Germ.FB S d O}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
theorem _root_.solution {B₂ : Germ.FB R d O} {C₂ : Germ.FB S d O} {φ ψ : Germ.Pt R 1 d} {lam : Germ.PS R 2 d}
    (h₁ : IsMapOf f B C) (h₂ : IsMapOf f B₂ C₂) (I : IsIso B B₂ φ ψ lam) :
    IsIso C C₂ (mP f φ) (mP f ψ) (MvPowerSeries.map f lam) := by
  have hφ : Zp φ := I.c₁
  have hψ : Zp ψ := I.c₂
  refine ⟨zp_mP f hφ, zp_mP f hψ, ?_, ?_, ⟨?_, ?_⟩, ?_, fun a => ?_, ?_, ?_, ?_, fun a => ?_⟩
  · have h := congrArg (mP f) I.inv₁
    rwa [mapPoint_comp1' f _ hψ, mapPoint_pt] at h
  · have h := congrArg (mP f) I.inv₂
    rwa [mapPoint_comp1' f _ hφ, mapPoint_pt] at h
  · have h := congrArg (MvPowerSeries.map f) I.ax.1
    simpa only [map_ev2 f zp_zero (zp_pt 0), mapPoint_zero f, mapPoint_pt, map_one] using h
  · have h := congrArg (MvPowerSeries.map f) I.ax.2
    simpa only [map_ev2 f (zp_pt 0) zp_zero, mapPoint_zero f, mapPoint_pt, map_one] using h
  · have h := congrArg (mP f) I.law
    simp only [mapPoint_comp1' f _ (zp_add _ (zp_pt _) (zp_pt _)), mapPoint_comp1' f _ (zp_pt _),
      mapPoint_add h₁ (zp_comp1 hφ (zp_pt _)) (zp_comp1 hφ (zp_pt _)), mapPoint_add h₂ (zp_pt _) (zp_pt _), mapPoint_pt] at h
    simpa only [mapPoint_comp1' f _ (zp_pt _), mapPoint_pt] using h
  · have h := congrArg (mP f) (I.act a)
    rwa [mapPoint_comp1' f _ (zp_act _ _), mapPoint_comp1' f _ hφ, mapPoint_act h₁, mapPoint_act h₂] at h
  · have h := congrArg (MvPowerSeries.map f) I.ph1
    simp (maxDischargeDepth := 6) only [map_mul, map_ev2 f, map_ev3 f, mapPoint_comp1' f, mapPoint_add h₂, mapPoint_pt,
      ← h₁.ph1, ← h₂.ph1, hφ, zp_pt, zp_comp1, zp_add] at h
    exact h
  · have h := congrArg (MvPowerSeries.map f) I.ph2
    simp (maxDischargeDepth := 6) only [map_mul, map_ev2 f, map_ev3 f, mapPoint_comp1' f, mapPoint_add h₂, mapPoint_pt,
      ← h₁.ph2, ← h₂.ph2, hφ, zp_pt, zp_comp1, zp_add] at h
    exact h
  · have h := congrArg (MvPowerSeries.map f) I.sy
    simp (maxDischargeDepth := 6) only [map_mul, map_ev2 f, mapPoint_comp1' f, mapPoint_pt,
      ← h₁.sy, ← h₂.sy, hφ, zp_pt, zp_comp1] at h
    exact h
  · have h := congrArg (MvPowerSeries.map f) (I.ad a)
    simp (maxDischargeDepth := 6) only [map_mul, map_ev2 f, mapPoint_comp1' f, mapPoint_act h₂, mapPoint_pt,
      ← h₁.ad, ← h₂.ad, hφ, zp_pt, zp_comp1, zp_act] at h
    exact h
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
