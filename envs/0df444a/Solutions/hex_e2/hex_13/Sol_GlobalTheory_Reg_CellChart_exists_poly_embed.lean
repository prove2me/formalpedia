-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.exists_poly_embed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:27:27.31794+00:00
-- url     : https://prove2.me/submissions/1180bfb1-540e-43a6-9a78-05ffec65aafa

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_20.hex_49.Thm_GlobalTheory_polyChartHom_C
import Theorems.hex_01.hex_cd.Thm_GlobalTheory_polyChartHom_X
import Theorems.hex_4a.hex_b2.Thm_GlobalTheory_polyChartHom_injective
import Theorems.hex_59.hex_67.Thm_GlobalTheory_polyChartHom_range
import Theorems.hex_49.hex_36.Thm_GlobalTheory_polyChart_smooth_fraction_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution {K κ A V : Type} [Field K] [Field κ] [Algebra K κ] [CommRing A] [Algebra K A] [Finite V]
    (f : A →ₐ[K] κ) (hf : Function.Injective f) (hfr : ∀ y : κ, ∃ a b : A, b ≠ 0 ∧ y * f b = f a)
    (e : FractionRing (MvPolynomial V κ) ≃ₐ[κ] FractionRing (MvPolynomial V κ)) :
    ∃ θ : MvPolynomial V A →ₐ[K] FractionRing (MvPolynomial V κ), Function.Injective θ ∧
      (∀ a, θ (MvPolynomial.C a) = algebraMap κ _ (f a)) ∧
      (∀ v, θ (MvPolynomial.X v) = e (algebraMap (MvPolynomial V κ) _ (MvPolynomial.X v))) ∧
      ∀ x, ∃ a ∈ θ.range, ∃ b ∈ θ.range, b ≠ 0 ∧ x * b = a := by
  let θ₀ : MvPolynomial V A →ₐ[K] FractionRing (MvPolynomial V κ) :=
    (polyChartHom V f.range).comp (MvPolynomial.mapAlgHom f.rangeRestrict)
  have hs : Function.Surjective (MvPolynomial.mapAlgHom (σ := V) f.rangeRestrict) :=
    MvPolynomial.map_surjective _ f.rangeRestrict_surjective
  have hi : Function.Injective (MvPolynomial.mapAlgHom (σ := V) f.rangeRestrict) :=
    MvPolynomial.map_injective _ fun a b h => hf (congrArg Subtype.val h)
  refine ⟨(e.toAlgHom.restrictScalars K).comp θ₀, e.injective.comp ((polyChartHom_injective V _).comp hi),
    fun a => ?_, fun v => ?_, fun x => ?_⟩
  · show e (polyChartHom V f.range (MvPolynomial.map _ (MvPolynomial.C a))) = _
    rw [MvPolynomial.map_C, polyChartHom_C, e.commutes]
    rfl
  · show e (polyChartHom V f.range (MvPolynomial.map _ (MvPolynomial.X v))) = _
    rw [MvPolynomial.map_X, polyChartHom_X]
  · obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hq, hx⟩ :=
      (polyChart_smooth_fraction_lift K κ V f.range _ (polyChartHom_range V f.range)).2.1 (fun y => by
        obtain ⟨a, b, hb, hy⟩ := hfr y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, fun h0 => hb (hf (h0.trans (map_zero f).symm)), hy⟩) (e.symm x)
    obtain ⟨p, rfl⟩ := hs p
    obtain ⟨q, rfl⟩ := hs q
    refine ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, fun h0 => hq (e.injective (h0.trans (map_zero e).symm)), ?_⟩
    have := congrArg e hx
    rw [map_mul, e.apply_symm_apply] at this
    exact this
end GlobalTheory.Reg.CellChart
