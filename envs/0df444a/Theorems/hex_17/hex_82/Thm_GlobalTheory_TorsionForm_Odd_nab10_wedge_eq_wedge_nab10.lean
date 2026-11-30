-- Prove2me | Theorems.hex_17.hex_82.Thm_GlobalTheory_TorsionForm_Odd_nab10_wedge_eq_wedge_nab10
-- name    : GlobalTheory.TorsionForm.Odd.nab10_wedge_eq_wedge_nab10
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:57.819048+00:00
-- url     : https://prove2.me/theorems/178271c3-fc0a-5a4f-b4c9-d0e0ffa553b9
-- title:
--   Odd: nab10 wedge eq wedge nab10
-- statement:
--   The Odd construction uses the nab10 wedge eq wedge nab10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L88-L91

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Odd.nab10_wedge_eq_wedge_nab10 (h : Pt E g → ℝ) (k : Fin (n + n + g)) {σ : Pt E g → Ext (n + n + g)}
    {P : Pt E g} (hσ : DifferentiableAt ℝ σ P) (v : Pt E g) :
    pointDifference h (fun Q => wedge k (σ Q)) P v = wedge k (pointDifference h σ P v) := by sorry
