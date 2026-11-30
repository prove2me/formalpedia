-- Prove2me | Theorems.hex_24.hex_cd.Thm_ModelDimension_exists_local_chart_centre
-- name    : ModelDimension.exists_local_chart_centre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:39:41.552663+00:00
-- url     : https://prove2.me/theorems/24cdb07d-6d65-5894-bfe1-f8e5b5447aaf
-- title:
--   Model Dimension: exists local chart centre
-- statement:
--   The Model Dimension construction uses the exists local chart centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLocalChartCentre.lean#L27-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLocalChartCentre.lean#L27-L70

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_1f.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenMapEqOfFactor
import Definitions.hex_26.hex_ef.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLocalChartCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open ModelDimension

theorem ModelDimension.exists_local_chart_centre : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type) (x : κ → Ω), CoordTie ℤ ξ x → ∀ (A : Subring Ω) [IsLocalRing A] (c : κ), x c ≠ 0 → (∀ c', x c' / x c ∈ A) → ∃ (zq : Spec (CommRingCat.of A) ⟶ X) (hc : genPt ξ ⤳ centre zq), Spec.map (CommRingCat.ofHom (algebraMap A Ω)) ≫ zq = ξ ∧ InChart ξ x c ⟨centre zq, hc⟩ ∧ (∀ a ∈ regAt ξ ⟨centre zq, hc⟩, a ∈ A) ∧ (∀ a ∈ regAt ξ ⟨centre zq, hc⟩, a ≠ 0 → a⁻¹ ∈ A → a⁻¹ ∈ regAt ξ ⟨centre zq, hc⟩) := by sorry
