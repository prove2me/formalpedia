-- Prove2me | solution 1 for GlobalTheory.ZJ.Core.exists_add_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:41:25.060132+00:00
-- url     : https://prove2.me/submissions/953080ce-1325-4dcf-aafd-11ac5535b4a1

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_ZJ_AddExt_isPullback_a
import Theorems.hex_85.hex_00.Thm_GlobalTheory_ZJ_AddExt_isPullback_square
import Theorems.hex_bb.hex_a1.Thm_GlobalTheory_ZJ_AddExt_isIntegral_and_normal
import Theorems.hex_2a.hex_a3.Thm_GlobalTheory_ZJ_AddExt_exists_test
import Theorems.hex_93.hex_ce.Thm_GlobalTheory_ZJ_AddExt_centre_eq
import Theorems.hex_3e.hex_53.Thm_GlobalTheory_existsUnique_extension_of_finite_specializations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ
open AddExt
namespace GlobalTheory.ZJ
namespace Core
theorem _root_.solution : ∀ C : Core, C.HasTests → SmoothOfRelativeDimension C.g C.GG.hom → C.TestCart → C.FibLaw → ∃ m : C.GG ⊗ C.GG ⟶ C.GG, ∀ φ₂ : (C.A ⊗ C.A).left ⟶ (C.GG ⊗ C.GG).left, IsSquare C.a φ₂ → φ₂ ≫ m.left = (μ[C.A]).left ≫ C.a := by
  intro C hT hS hC hF
  have hA := isPullback_a C
  have : Smooth C.GG.hom := SmoothOfRelativeDimension.smooth C.g _
  let φ : (C.A ⊗ C.A).left ⟶ (C.GG ⊗ C.GG).left :=
    pullback.map C.A.hom C.A.hom C.GG.hom C.GG.hom C.a C.a C.U.ι hA.w.symm hA.w.symm
  have hφ : IsSquare C.a φ := ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hp := isPullback_square C φ hφ
  have : IsOpenImmersion φ := MorphismProperty.of_isPullback hp.flip inferInstance
  obtain ⟨hI, hN, ⟨x₀⟩⟩ := isIntegral_and_normal C φ hφ
  have := C.lft
  have := C.qc
  have := C.flat
  have := C.proper
  have : IsLocallyNoetherian C.Z := LocallyOfFiniteType.isLocallyNoetherian C.π
  have : IsLocallyNoetherian C.P.left := LocallyOfFiniteType.isLocallyNoetherian C.P.hom
  have : QuasiCompact C.GG.hom := inferInstanceAs (QuasiCompact (C.G.ι ≫ C.P.hom))
  have : Smooth (C.GG ⊗ C.GG).hom := inferInstanceAs (Smooth (pullback.fst C.GG.hom C.GG.hom ≫ C.GG.hom))
  have : QuasiCompact (C.GG ⊗ C.GG).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst C.GG.hom C.GG.hom ≫ C.GG.hom))
  have wμ : (μ[C.A]).left ≫ C.A.hom = (C.A ⊗ C.A).hom := Over.w _
  obtain ⟨Φ, ⟨hΦ, hΦ'⟩, -⟩ := existsUnique_extension_of_finite_specializations (C.GG ⊗ C.GG).left
    ((C.GG ⊗ C.GG).hom ≫ C.π) hN C.Z C.P.left (C.GG ⊗ C.GG).hom C.P.hom C.G φ.opensRange
    (φ.isoOpensRange.inv ≫ (μ[C.A]).left ≫ C.a ≫ C.G.ι) ⟨_, x₀, rfl⟩
    (by
      have := C.cart.w
      rw [← φ.isoOpensRange_inv_comp]
      simp only [Category.assoc] at this ⊢
      rw [this, reassoc_of% wμ, hp.w])
    (fun σ _ => by
      refine ⟨{w | ∃ (p : ℕ) (_ : Fact p.Prime) (a : Sp (OO p) ⟶ (C.GG ⊗ C.GG).left)
        (a₀ : Sp (PadicAlgCl p) ⟶ (C.A ⊗ C.A).left) (b : Sp (OO p) ⟶ C.P.left), a (cPt p) = σ ∧
        a₀ ≫ φ = gPt p ≫ a ∧ gPt p ≫ b = a₀ ≫ (μ[C.A]).left ≫ C.a ≫ C.G.ι ∧
        b ≫ C.P.hom = a ≫ (C.GG ⊗ C.GG).hom ∧ b (cPt p) = w}, Set.Subsingleton.finite ?_, ?_, ?_⟩
      · rintro _ ⟨p, _, a, a₀, b, h1, h2, h3, h4, rfl⟩ _ ⟨q, _, a', a₁, b', h1', h2', h3', h4', rfl⟩
        exact centre_eq C hT hC hF φ hφ a a₀ h2 b h3 h4 a' a₁ h2' b' h3' h4' (h1.trans h1'.symm)
      · rintro _ ⟨p, _, a, a₀, b, h1, h2, h3, h4, rfl⟩
        obtain ⟨τ, c, d, -, -, rfl⟩ := exists_test C hT hC φ hφ a a₀ h2 b h3 h4
        rw [← Category.assoc, Scheme.Hom.comp_apply]
        exact Subtype.property _
      · intro p _ a a₀ b h1 h2 h3 h4
        refine ⟨p, inferInstance, a, a₀ ≫ φ.isoOpensRange.inv, b, h1, ?_, ?_, h4, rfl⟩
        · rw [Category.assoc, φ.isoOpensRange_inv_comp, h2]
        · rw [Category.assoc, h3])
  refine ⟨Over.homMk Φ hΦ', fun φ₂ h₂ => ?_⟩
  obtain rfl : φ₂ = φ := pullback.hom_ext (h₂.1.trans hφ.1.symm) (h₂.2.trans hφ.2.symm)
  change φ ≫ Φ = _
  rw [← cancel_mono C.G.ι, Category.assoc, Category.assoc, ← φ.isoOpensRange_hom_ι, Category.assoc, hΦ,
    Iso.hom_inv_id_assoc]
end Core
end GlobalTheory.ZJ
