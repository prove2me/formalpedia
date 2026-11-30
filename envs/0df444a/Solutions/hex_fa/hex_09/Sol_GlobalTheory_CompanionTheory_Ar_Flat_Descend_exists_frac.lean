-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:42.771381+00:00
-- url     : https://prove2.me/submissions/2a342b1d-adab-49dc-add4-9c7fee91b426

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_73.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_germ_closedPoint
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) (hg : IsCptGen ξ) (W : X.Opens)
    (hW : IsAffineOpen W) (hne : genPt ξ ∈ W) (ω : Ω) :
    ∃ b₁ b₂ : Γ(X, W), val ξ W hne b₂ ≠ 0 ∧ ω * val ξ W hne b₂ = val ξ W hne b₁ := by
  let x : W := ⟨genPt ξ, hne⟩
  letI := X.presheaf.algebra_section_stalk x
  haveI hloc := hW.isLocalization_stalk x
  have hfac : ∀ g, val ξ W hne g =
      (Scheme.stalkClosedPointTo ξ).hom (algebraMap Γ(X, W) (X.presheaf.stalk x.1) g) :=
    fun g => (germ_closedPoint ξ W hne g).symm
  obtain ⟨z, rfl⟩ := hg.bij.2 ω
  obtain ⟨⟨a, r⟩, h⟩ := IsLocalization.surj (S := X.presheaf.stalk x.1) (hW.primeIdealOf x).asIdeal.primeCompl z
  refine ⟨a, r, ?_, ?_⟩
  · rw [hfac]
    exact ((IsLocalization.map_units (X.presheaf.stalk x.1) r).map
      (Scheme.stalkClosedPointTo ξ).hom).ne_zero
  · rw [hfac, hfac, ← map_mul]
    exact congrArg _ h
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
