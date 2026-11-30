-- Prove2me | Theorems.hex_45.hex_f6.Thm_PositivityTheory_HtPt_Mg_level_tau
-- name    : PositivityTheory.HtPt.Mg.level_tau
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:56.064638+00:00
-- url     : https://prove2.me/theorems/45f6b401-99fe-55ba-9e6c-8c69001a8f90
-- title:
--   Mg: level tau
-- statement:
--   The Mg construction uses the level tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MgLevel.lean#L101-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MgLevel.lean#L101-L127

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_ef.hex_dd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MgLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {X : Scheme.{0}}
  {t : SAB H X} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {N : ℕ} {z : Ωˣ} {ev : D.La → (Over.mk ξ ⟶ t.G)}

theorem PositivityTheory.HtPt.Mg.level_tau : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), ∀ (X : Scheme.{0}) (t : SAB H X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (N : ℕ), 0 < N → ∀ (z : Ωˣ) (ev : D.La → (Over.mk ξ ⟶ t.G)), IsFullLevelAt D t ξ N z ev → ∃ τ : Multiplicative (D.La ⧸ LinearMap.range (N • (LinearMap.id : D.La →ₗ[𝓞 E] D.La))) →* (Over.mk ξ ⟶ t.G), Function.Injective τ ∧ (∀ a : D.La, τ (Multiplicative.ofAdd (Submodule.Quotient.mk a)) = ev a) ∧ (∀ s, τ s ^ N = 1) ∧ (∀ (k : Type) [Field k] (i : Ω →+* k) (g : Over.mk (spMap i ≫ ξ) ⟶ t.G), g ^ N = 1 → ∃ s, g.left = spMap i ≫ (τ s).left) ∧ Nat.card (D.La ⧸ LinearMap.range (N • (LinearMap.id : D.La →ₗ[𝓞 E] D.La))) = N ^ (Module.finrank ℚ E * (D.p + D.q)) := by sorry
