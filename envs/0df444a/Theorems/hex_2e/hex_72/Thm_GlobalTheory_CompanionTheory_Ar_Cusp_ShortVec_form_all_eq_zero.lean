-- Prove2me | Theorems.hex_2e.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_form_all_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec.form_all_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:09:55.524332+00:00
-- url     : https://prove2.me/theorems/2e722960-162e-5ee5-acac-480e8a192726
-- title:
--   Short Vec: form all eq zero
-- statement:
--   The Short Vec construction uses the form all eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumAttainedWithBounds.lean#L311-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumAttainedWithBounds.lean#L311-L348

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec.form_all_eq_zero (R : RiemLat E g Λ) {vr : ℝ} (hvr : 0 < vr)
    (a : Fin (Module.finrank ℚ E) → 𝓞 E) (hli : LinearIndependent ℚ (fun i => (a i : E)))
    (hb : ∀ i (s : E →+* ℂ), ‖s (a i)‖ ≤ vr) {x y : Λ} (hx : ‖per R x‖ < vr ^ (-(1 / 2 : ℝ)))
    (hy : ‖per R y‖ < vr ^ (-(1 / 2 : ℝ))) (c : 𝓞 E) : R.form (c • x) y = 0 := by sorry
