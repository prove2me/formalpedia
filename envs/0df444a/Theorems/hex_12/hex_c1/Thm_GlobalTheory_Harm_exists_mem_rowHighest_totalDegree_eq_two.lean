-- Prove2me | Theorems.hex_12.hex_c1.Thm_GlobalTheory_Harm_exists_mem_rowHighest_totalDegree_eq_two
-- name    : GlobalTheory.Harm.exists_mem_rowHighest_totalDegree_eq_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:04:57.685936+00:00
-- url     : https://prove2.me/theorems/12c15d28-eacc-58b2-b12f-00d5d26653c6
-- title:
--   Harm: exists mem row Highest total Degree eq two
-- statement:
--   The Harm construction uses the exists mem row Highest total Degree eq two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L516-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L516-L521

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}

theorem GlobalTheory.Harm.exists_mem_rowHighest_totalDegree_eq_two :
    ∃ P ∈ rowHighest ℤ (fun (_ : Unit) (_ : Fin 1) => 1) (fun _ (_ : Fin 1) => 1),
      P = (X (xVar () 0 0) * X (yVar () 0 1) : Poly ℤ Unit 1 1 (Fin 2)) ∧ P.totalDegree = 2 := by sorry
