-- Prove2me | Theorems.hex_41.hex_63.Thm_LevelTowerAlt_cm_bij
-- name    : LevelTowerAlt.cm_bij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:23.846687+00:00
-- url     : https://prove2.me/theorems/4163d55d-ffce-505b-99a1-892a87615c17
-- title:
--   Level Tower Alt: cm bij
-- statement:
--   The Level Tower Alt construction uses the cm bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L254-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L254-L278

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
omit [Fintype Ψ]

theorem LevelTowerAlt.cm_bij {σ : Ψ → (𝓞 E →+* ℂ)} (hσ : IsCMFam σ) :
    Function.Bijective (Sum.elim σ fun τ => (starRingEnd ℂ).comp (σ τ)) := by sorry
