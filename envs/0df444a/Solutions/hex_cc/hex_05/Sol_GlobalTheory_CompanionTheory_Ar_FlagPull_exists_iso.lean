-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:43:50.410138+00:00
-- url     : https://prove2.me/submissions/9265962d-4428-4130-adb0-7667c433c228

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_b6.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_genMap_bijective
import Theorems.hex_43.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_exists_field_iso_same_spec
import Theorems.hex_3c.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_spec_genMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X : Scheme.{0}} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂]
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution {ξ₁ : Spec (CommRingCat.of Ω₁) ⟶ X} {ξ₂ : Spec (CommRingCat.of Ω₂) ⟶ X} (h₁ : IsCptGen ξ₁)
    (h₂ : IsCptGen ξ₂) (e : genPt ξ₁ = genPt ξ₂) : ∃ ψ : Ω₁ ≃+* Ω₂, spMap ψ.toRingHom ≫ ξ₁ = ξ₂ := by
  have hs₁ : genPt ξ₁ ⤳ genPt ξ₁ := specializes_rfl
  have hs₂ : genPt ξ₂ ⤳ genPt ξ₁ := specializes_of_eq e.symm
  have b₁ := genMap_bijective h₁ ⟨genPt ξ₁, hs₁⟩ rfl
  have b₂ := genMap_bijective h₂ ⟨genPt ξ₁, hs₂⟩ e.symm
  have a₁ := RegAtDom.spec_genMap ξ₁ (genPt ξ₁) hs₁
  have a₂ := RegAtDom.spec_genMap ξ₂ (genPt ξ₁) hs₂
  exact exists_field_iso_same_spec (R := X.presheaf.stalk (genPt ξ₁)) _ _ b₁ b₂ (X.fromSpecStalk (genPt ξ₁)) a₁ a₂
end GlobalTheory.CompanionTheory.Ar.FlagPull
