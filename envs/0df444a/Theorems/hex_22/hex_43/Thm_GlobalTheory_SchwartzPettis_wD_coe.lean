-- Prove2me | Theorems.hex_22.hex_43.Thm_GlobalTheory_SchwartzPettis_wD_coe
-- name    : GlobalTheory.SchwartzPettis.wD_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:05:44.72826+00:00
-- url     : https://prove2.me/theorems/224377c0-8d47-4927-9e98-1295ef9c2e87
-- title:
--   Schwartz Pettis: w D coe
-- statement:
--   The Schwartz Pettis construction uses the w D coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L75-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L75-L75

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

theorem GlobalTheory.SchwartzPettis.wD_coe (k n : ℕ) (f : 𝓢(V, ℂ)) (x : V) : wD k n f (x : OnePoint V) = ‖x‖ ^ k • iteratedFDeriv ℝ n f x := by sorry
