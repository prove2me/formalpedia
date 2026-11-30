-- Prove2me | Theorems.hex_3c.hex_08.Thm_GlobalTheory_T_exists_sub_mem_maximalIdeal_pointedEtaleNeighbourhood
-- name    : GlobalTheory.T.exists_sub_mem_maximalIdeal_pointedEtaleNeighbourhood
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:57.23114+00:00
-- url     : https://prove2.me/theorems/3c087930-0f60-5768-9141-c2d7d69881f1
-- title:
--   T: exists sub mem maximal Ideal pointed Etale Neighbourhood
-- statement:
--   The T construction uses the exists sub mem maximal Ideal pointed Etale Neighbourhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubMemMaximalIdealPointedEtaleNeighbourhooStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubMemMaximalIdealPointedEtaleNeighbourhooStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealPointedEtaleNeighbourhoo
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_f8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealPointedEtaleNeighbourhooStatement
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

theorem GlobalTheory.T.exists_sub_mem_maximalIdeal_pointedEtaleNeighbourhood : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) (b : i.B), ∃ r : R, b - algebraMap R i.B r ∈ maximalIdeal i.B := by sorry
