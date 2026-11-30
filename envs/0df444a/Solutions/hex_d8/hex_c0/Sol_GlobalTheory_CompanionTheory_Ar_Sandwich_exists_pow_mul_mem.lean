-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:09:00.944175+00:00
-- url     : https://prove2.me/submissions/eaf84ce9-4a8b-408a-8a6e-aabae440897b

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution (U : X.Opens) (hU : IsAffineOpen U) (hall : ∀ x ∈ U, genPt ξ ⤳ x) (hg : genPt ξ ∈ U)
    (N : ℕ) (hN : (N : Ω) ≠ 0) (f : Ω) (hf : ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q N → f ∈ regAt ξ q) :
    ∃ k : ℕ, ∀ q : Cpt ξ, q.1 ∈ U → (N : Ω) ^ k * f ∈ regAt ξ q := by
  let φ : Γ(X, U) →+* Ω := (Scheme.stalkClosedPointTo ξ).hom.comp (X.presheaf.germ U (genPt ξ) hg).hom
  have key : ∀ (q : Cpt ξ) (hq : q.1 ∈ U) (r : Γ(X, U)), genMap ξ q ((X.presheaf.germ U q.1 hq).hom r) = φ r := by
    intro q hq r
    have : X.presheaf.germ U q.1 hq ≫ X.presheaf.stalkSpecializes q.2 = X.presheaf.germ U (genPt ξ) hg :=
      TopCat.Presheaf.germ_stalkSpecializes _ _ _
    have e2 := congrArg (fun g => g ≫ Scheme.stalkClosedPointTo ξ) this
    exact congrArg (fun g => g.hom r) e2
  let I : Ideal Γ(X, U) :=
    { carrier := {r | ∃ r', φ r * f = φ r'}
      add_mem' := by
        rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' + b', by rw [map_add, add_mul, ha, hb, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨a', ha⟩
        exact ⟨c * a', by rw [smul_eq_mul, map_mul, _root_.mul_assoc, ha, map_mul]⟩ }
  have hrad : (N : Γ(X, U)) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hIJ, hJ⟩
    by_contra hNJ
    let y : PrimeSpectrum Γ(X, U) := ⟨J, hJ⟩
    have hy : hU.fromSpec y ∈ U := by
      change hU.fromSpec y ∈ (U : Set X)
      rw [← hU.range_fromSpec]
      exact ⟨y, rfl⟩
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hU.fromSpec y, hy⟩ : U)
    haveI hloc : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec y)) :=
      hU.isLocalization_stalk' y hy
    let q : Cpt ξ := ⟨hU.fromSpec y, hall _ hy⟩
    have hu : IsUnit ((X.presheaf.germ U q.1 hy).hom (N : Γ(X, U))) :=
      IsLocalization.map_units (M := y.asIdeal.primeCompl) (X.presheaf.stalk (hU.fromSpec y)) ⟨(N : Γ(X, U)), hNJ⟩
    have hφN : φ (N : Γ(X, U)) = N := map_natCast φ N
    have hunit : unitAt ξ q N := by
      refine ⟨hN, ⟨_, (key q hy _).trans hφN⟩, ⟨((hu.unit⁻¹ : _ˣ) : X.presheaf.stalk q.1), ?_⟩⟩
      have := map_units_inv (genMap ξ q) hu.unit
      rw [this, IsUnit.unit_spec, key q hy, hφN]
    obtain ⟨s, rfl⟩ := hf q hy hunit
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj y.asIdeal.primeCompl s
    refine t.2 (hIJ ⟨r, ?_⟩)
    have h1 := congrArg (genMap ξ q) hrt
    rw [map_mul] at h1
    have h2 : genMap ξ q (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) t) = φ t := key q hy _
    have h3 : genMap ξ q (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) r) = φ r := key q hy _
    rw [h2, h3] at h1
    rw [mul_comm]
    exact h1
  obtain ⟨k, r', hk⟩ := hrad
  refine ⟨k, fun q hq => ⟨(X.presheaf.germ U q.1 hq).hom r', ?_⟩⟩
  rw [key q hq, ← hk]
  simp
end GlobalTheory.CompanionTheory.Ar.Sandwich
