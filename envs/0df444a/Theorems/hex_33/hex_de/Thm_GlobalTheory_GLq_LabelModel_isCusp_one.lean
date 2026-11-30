-- Prove2me | Theorems.hex_33.hex_de.Thm_GlobalTheory_GLq_LabelModel_isCusp_one
-- name    : GlobalTheory.GLq.LabelModel.isCusp_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:07:05.48627+00:00
-- url     : https://prove2.me/theorems/33de39d3-3426-5c90-b921-42284daf3c80
-- title:
--   Label Model: is Cusp one
-- statement:
--   The Label Model construction uses the is Cusp one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfPow.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfPow.lean#L168-L169

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelModel
variable (g : ℕ) [hg : Fact g.Prime]

theorem GlobalTheory.GLq.LabelModel.isCusp_one (χ : Gn g 1 → ℂ) : IsCusp χ ↔ IsIrr χ := by sorry
