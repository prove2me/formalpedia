-- Prove2me | solution 1 for PositivityTheory.Xgn.SameGenericPointCharts.chart_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:39:43.137388+00:00
-- url     : https://prove2.me/submissions/a04b938b-afb9-4e7f-9478-150b418d3339

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Theorems.hex_c9.hex_01.Thm_PositivityTheory_Xgn_SameGenericPointCharts_genMap_eq
import Theorems.hex_61.hex_36.Thm_PositivityTheory_Xgn_SameGenericPointCharts_spec_closed
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SameGenericPointCharts
namespace PositivityTheory.Xgn.SameGenericPointCharts
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    {κ : Type} (x : κ → Ω) (T : CoordTie ℤ ξ x) (c : κ) (hc : x c ≠ 0)
    {R : Type} [CommRing R] [IsLocalRing R] (φ : R →+* Ω) (hφ : Function.Injective φ)
    (hx : ∀ c', x c' / x c ∈ φ.range) (w : Spec (CommRingCat.of R) ⟶ X)
    (hw : Spec.map (CommRingCat.ofHom φ) ≫ w = ξ) :
    ∃ h : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ w (IsLocalRing.closedPoint R), InChart ξ x c ⟨_, h⟩ := by
  have h := spec_closed ξ φ w hw
  refine ⟨h, hc, fun c' => ?_⟩
  obtain ⟨c₀, h0, hreg⟩ := T.cover ⟨_, h⟩
  obtain ⟨a, ha⟩ := hreg c
  obtain ⟨b, hb⟩ := hx c₀
  have ha' : φ ((Scheme.stalkClosedPointTo w).hom a) = x c / x c₀ := by
    rw [← ha, genMap_eq ξ φ w hw h]; rfl
  have hu : IsUnit ((Scheme.stalkClosedPointTo w).hom a) := by
    refine IsUnit.of_mul_eq_one b (hφ ?_)
    rw [map_mul, ha', hb, map_one]
    field_simp
  have hu' : IsUnit a := IsLocalHom.map_nonunit _ hu
  obtain ⟨a', haa⟩ := hu'.exists_right_inv
  have h1 : genMap ξ ⟨_, h⟩ a' = x c₀ / x c := by
    have := congrArg (genMap ξ ⟨_, h⟩) haa
    rw [map_mul, map_one, ha] at this
    rw [eq_inv_of_mul_eq_one_right this, inv_div]
  have : x c' / x c = x c' / x c₀ * (x c₀ / x c) := by field_simp
  rw [this]
  exact mul_mem (hreg c') ⟨a', h1⟩
end PositivityTheory.Xgn.SameGenericPointCharts
