-- Prove2me | Theorems.hex_1e.hex_f1.Thm_GlobalTheory_SchwartzPettis_norm_wD
-- name    : GlobalTheory.SchwartzPettis.norm_wD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:00:13.559387+00:00
-- url     : https://prove2.me/theorems/1ef169a3-4378-405a-a92b-b6b03ab523ce
-- title:
--   Schwartz Pettis: norm w D
-- statement:
--   The Schwartz Pettis construction uses the norm w D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L79-L86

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

theorem GlobalTheory.SchwartzPettis.norm_wD (k n : ℕ) (f : 𝓢(V, ℂ)) : ‖wD k n f‖ = SchwartzMap.seminorm ℂ k n f := by sorry
