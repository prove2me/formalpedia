-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_bdryChart_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:57:34.687916+00:00
-- url     : https://prove2.me/submissions/423d9678-2ca9-44d5-8c25-d26fbe430503

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_52.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOfSmoothStatement
import Definitions.hex_0a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EventuallyOneTmulAdicIntegralCoords
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_1b.hex_1d.Thm_GlobalTheory_CompanionTheory_Relay_lie_model_free_of_smooth
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_ObjMaps_exists_sab_id
import Theorems.hex_95.hex_a5.Thm_GlobalTheory_T_lie_model_free_of_smooth
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (y : Sp ℂ ⟶ Xo.X) (n a : ℕ), a ≤ n → y ≫ Xo.s = spMap σ →
    ∃ C : BdryChart Xo σ n a, ∀ z, C.pt z ≫ C.k = y := by
  intro E _ _ _ H D l Xo σ y n a ha hy
  obtain ⟨t, ⟨m⟩⟩ := exists_sab y Xo.univ.t
  obtain ⟨i, -⟩ := ObjMaps.exists_sab_id t
  have := t.semi.smooth
  have := t.semi.geomConnected
  have : ConnectedSpace t.G.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := t.G.hom) (𝟙 _) (𝟙 _) t.G.hom
      (IsPullback.of_horiz_isIso ⟨by simp⟩)
  obtain ⟨g, hg⟩ := exists_dim_of_preconnected t.G.hom (eSec t.G (default : PrimeSpectrum ℂ))
  obtain ⟨F, _, _, ⟨M⟩⟩ := lieModel_exists _ t.G ℂ (𝟙 _)
  obtain ⟨b⟩ := GlobalTheory.T.lie_model_free_of_smooth _ t.G g hg ℂ (𝟙 _) F M
  refine ⟨{ a_le := ha, R := ℂ, t := t, g := g, dim := hg, M := lieModelOfEquiv M b.equivFun.symm,
            ψ := fun _ => RingHom.id ℂ, hol := ⟨Metric.isOpen_ball, fun r => differentiableOn_const _⟩,
            V := Sp ℂ, j := 𝟙 _, j_open := inferInstance, k := y, tV := t, m₁ := i, m₂ := m,
            pt := fun _ => 𝟙 _, pt_eq := fun z _ => ⟨by simp [spMap], by simpa using hy⟩ }, fun z => Category.id_comp _⟩
end GlobalTheory.CompanionTheory.Ar.Flat
