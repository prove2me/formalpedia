-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFrames.lieMult_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:59.532832+00:00
-- url     : https://prove2.me/submissions/353fae64-fc16-4ec6-98b5-ac6d625bd079

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_e1.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtendsStatement
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializesStatement
import Definitions.hex_21.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPointStatement
import Definitions.hex_1b.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsActionComplexPointStatement
import Definitions.hex_17.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointValueHolomorphic
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_rt0_conj_neg_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LocFrames
theorem _root_.solution (y : Sp ℂ ⟶ Xo.XF c) (σ : c.F →+* ℂ) (τ : E →+* ℂ) (hy : y ≫ pullback.snd _ _ = spMap σ)
    (hτ : τ (H.rt : E) = H.rt0) :
    LieMult Xo.univ.t.act (under y) (σ.comp (tauIn c τ)) D.p ∧
      LieMult Xo.univ.t.act (under y) (σ.comp (tauIn c (ComplexEmbedding.conjugate τ))) D.q := by
  have hs : under y ≫ Xo.s = spMap (σ.comp (IntermediateField.inclusion c.le).toRingHom) := by
    change (y ≫ pullback.fst _ _) ≫ Xo.s = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hy]
    simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hdet := (Xo.univ.geom ℂ (under y) _ hs).1
  have e1 : tauIn c τ H.rt = IntermediateField.inclusion c.le (baseKA l).ρ := Subtype.ext hτ
  have e2 : tauIn c (ComplexEmbedding.conjugate τ) H.rt = -IntermediateField.inclusion c.le (baseKA l).ρ := by
    apply Subtype.ext
    show starRingEnd ℂ (τ (H.rt : E)) = - H.rt0
    rw [hτ]
    exact GlobalTheory.CompanionTheory.Ar.EigRank.rt0_conj_neg_ne_zero H.d_prime.pos H.sqrt_neg_disc_sq
  refine ⟨(hdet _).1 ?_, (hdet _).2 ?_⟩
  · simp only [RingHom.comp_apply, e1]
    rfl
  · simp only [RingHom.comp_apply, e2, map_neg]
    intro h
    have h0 : σ (IntermediateField.inclusion c.le (baseKA l).ρ) = 0 := by
      have h2 : (2 : ℂ) * σ (IntermediateField.inclusion c.le (baseKA l).ρ) = 0 := by
        have : -σ (IntermediateField.inclusion c.le (baseKA l).ρ) =
          σ (IntermediateField.inclusion c.le (baseKA l).ρ) := h
        linear_combination -this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 : ((baseKA l).ρ : ℂ) = 0 := by
      have := (map_eq_zero σ).1 h0
      exact congrArg Subtype.val this
    have h3 : (H.rt0 : ℂ) = 0 := h1
    have h4 := H.sqrt_neg_disc_sq
    rw [h3] at h4
    have h5 : ((H.d : ℕ) : ℂ) = 0 := by simpa using h4.symm
    exact H.d_prime.ne_zero (Nat.cast_eq_zero.mp h5)
end GlobalTheory.CompanionTheory.Ar.LocFrames
