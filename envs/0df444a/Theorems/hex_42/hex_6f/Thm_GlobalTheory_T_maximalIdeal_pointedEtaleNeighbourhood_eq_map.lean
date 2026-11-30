-- Prove2me | Theorems.hex_42.hex_6f.Thm_GlobalTheory_T_maximalIdeal_pointedEtaleNeighbourhood_eq_map
-- name    : GlobalTheory.T.maximalIdeal_pointedEtaleNeighbourhood_eq_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:46:44.163558+00:00
-- url     : https://prove2.me/theorems/426f90a3-7b71-5db0-9237-b971ceece016
-- title:
--   T: maximal Ideal pointed Etale Neighbourhood eq map
-- statement:
--   The T construction uses the maximal Ideal pointed Etale Neighbourhood eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealPointedEtaleNeighbourhoodEqMapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealPointedEtaleNeighbourhoodEqMapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMap
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_a8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.maximalIdeal_pointedEtaleNeighbourhood_eq_map : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), maximalIdeal i.B = (maximalIdeal R).map (algebraMap R i.B) := by sorry
