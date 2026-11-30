-- Prove2me | Theorems.hex_3d.hex_dc.Thm_GlobalTheory_SchwartzPettis_exists_integral
-- name    : GlobalTheory.SchwartzPettis.exists_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:10:49.063636+00:00
-- url     : https://prove2.me/theorems/3ddce343-043e-46bb-8706-70e7bda136c8
-- title:
--   Schwartz Pettis: exists integral
-- statement:
--   The Schwartz Pettis construction uses the exists integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L152-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L152-L190

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {T : Type} [MeasurableSpace T] {μ : Measure T}

theorem GlobalTheory.SchwartzPettis.exists_integral (f : T → 𝓢(V, ℂ)) (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) μ)
    (hb : ∀ k n, ∃ b : T → ℝ, Integrable b μ ∧ ∀ t, SchwartzMap.seminorm ℂ k n (f t) ≤ b t) :
    ∃ g : 𝓢(V, ℂ), (∀ y, g y = ∫ t, f t y ∂μ) ∧
      ∀ L : 𝓢(V, ℂ) →L[ℂ] ℂ, Integrable (fun t => L (f t)) μ ∧ L g = ∫ t, L (f t) ∂μ := by sorry
