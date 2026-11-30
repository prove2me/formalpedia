-- Prove2me | Theorems.hex_43.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_exists_field_iso_same_spec
-- name    : GlobalTheory.CompanionTheory.Ar.FlagPull.exists_field_iso_same_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:19:52.365555+00:00
-- url     : https://prove2.me/theorems/4305e667-1df3-56d4-9fbd-13b046d1f637
-- title:
--   Flag Pull: exists field iso same spec
-- statement:
--   The Flag Pull construction uses the exists field iso same spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L428-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L428-L444

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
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

theorem GlobalTheory.CompanionTheory.Ar.FlagPull.exists_field_iso_same_spec {R : CommRingCat.{0}} (g₁ : R →+* Ω₁) (g₂ : R →+* Ω₂) (b₁ : Function.Bijective g₁)
    (b₂ : Function.Bijective g₂) (F : Spec R ⟶ X) {ξ₁ : Spec (CommRingCat.of Ω₁) ⟶ X}
    {ξ₂ : Spec (CommRingCat.of Ω₂) ⟶ X} (a₁ : Spec.map (CommRingCat.ofHom g₁ : R ⟶ CommRingCat.of Ω₁) ≫ F = ξ₁)
    (a₂ : Spec.map (CommRingCat.ofHom g₂ : R ⟶ CommRingCat.of Ω₂) ≫ F = ξ₂) :
    ∃ ψ : Ω₁ ≃+* Ω₂, spMap ψ.toRingHom ≫ ξ₁ = ξ₂ := by sorry
