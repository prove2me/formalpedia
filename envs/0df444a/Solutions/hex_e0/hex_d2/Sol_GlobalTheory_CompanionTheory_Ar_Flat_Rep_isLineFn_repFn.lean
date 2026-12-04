-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.isLineFn_repFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:32:48.663568+00:00
-- url     : https://prove2.me/submissions/1101e358-c9fb-47cd-ba3a-e3d93844baf7

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_c0.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombMatrixMulStatement
import Definitions.hex_4e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombIdentityMatrixStatement
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorLinearCombinationStatement
import Definitions.hex_9d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombFieldExtensionStatement
import Definitions.hex_7c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtensionStatement
import Definitions.hex_66.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportionalStatement
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
import Definitions.hex_bd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndepStatement
import Definitions.hex_e0.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationTangentCombStatement
import Definitions.hex_a3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationFieldExtStatement
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_f6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEigenLineGenerator
import Theorems.hex_89.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_comb_mul
import Theorems.hex_55.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_spMap_inj
import Theorems.hex_78.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_frame_det
import Theorems.hex_56.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_repFn_eq
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_exists_isGen
import Theorems.hex_c0.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_isGen_base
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {U : Set (Xo.XF c)}
variable (Z : CptOver Y U) (τ : E →+* ℂ) (a : ⋀[Z.Ω]^D.p Z.V) (b : ⋀[Z.Ω]^D.q Z.V)
variable {Z τ a b}
variable (hβ : Function.Injective β ∧ IsNoetherianRing O ∧ ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a)
  (hτ : τ (H.rt : E) = H.rt0)
  (hg : IsLineGenOn (Z.eig τ) (Z.eig (ComplexEmbedding.conjugate τ)) D.p D.q a b Z.genFib)
include hβ hτ hg
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep
theorem _root_.solution : IsLineFn U τ (repFn Z τ a b) where
  ne F _ βF y v w hfr := by
    obtain ⟨r, hr, h⟩ := exists_isGen hβ hτ hg hfr
    rwa [repFn_eq hβ hτ hg h]
  chg F _ βF y v w v' w' A B hfr hfr' hA hB := by
    obtain ⟨r, -, h⟩ := exists_isGen hβ hτ hg hfr
    obtain ⟨v₀, w₀, r₀, A₀, B₀, hR, a₀, b₀, d₀, e₀⟩ := id h
    have hR' := hR
    obtain ⟨βF', -, -, -, -, hfr₀, -⟩ := hR'
    obtain rfl : βF = βF' := spMap_inj (hfr.1.symm.trans hfr₀.1)
    have dA : A.det ≠ 0 := frame_det hfr.2.2.1 hfr'.2.2.1 hA
    have h' : IsGen Z τ a b y v' w' (r₀ * (B * B₀).det / (A * A₀).det) :=
      ⟨v₀, w₀, r₀, A * A₀, B * B₀, hR, comb_mul (fun k => (hfr₀.2.2.1.1 k).1) a₀ hA,
        comb_mul (fun k => (hfr₀.2.2.2.1 k).1) b₀ hB, by rw [Matrix.det_mul]; exact mul_ne_zero dA d₀,
        div_mul_cancel₀ _ (by rw [Matrix.det_mul]; exact mul_ne_zero dA d₀)⟩
    rw [repFn_eq hβ hτ hg h, repFn_eq hβ hτ hg h', Matrix.det_mul, Matrix.det_mul]
    have : r = r₀ * B₀.det / A₀.det := by field_simp; exact e₀
    rw [this]
    field_simp
  nat F F' _ _ f βF y v w y' v' w' hfr hy hv hw := by
    subst hy
    obtain ⟨r, -, h⟩ := exists_isGen hβ hτ hg hfr
    rw [repFn_eq hβ hτ hg h, repFn_eq hβ hτ hg (isGen_base f hv hw h)]
end GlobalTheory.CompanionTheory.Ar.Flat.Rep
