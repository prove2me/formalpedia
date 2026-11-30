-- Prove2me | Theorems.hex_18.hex_9c.Thm_P2M_GlobalTheory_EZ_fc_succ_eq___846084a4dc26
-- name    : P2M_GlobalTheory_EZ_fc_succ_eq___846084a4dc26
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:44.759934+00:00
-- url     : https://prove2.me/theorems/189c5259-feac-5c20-830d-1eb694d6aa78
-- title:
--   P2 M Global Theory EZ fc succ eq   846084a4dc26: P2 M Global Theory EZ fc succ eq   846084a4dc26
-- statement:
--   The P2 M Global Theory EZ fc succ eq   846084a4dc26 construction uses the P2 M Global Theory EZ fc succ eq   846084a4dc26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCompShuffleHomotopicId.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCompShuffleHomotopicId.lean#L12-L16

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeContractingHomotopy
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommDStatement
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCompShuffleHomotopicId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ

theorem P2M_GlobalTheory_EZ_fc_succ_eq___846084a4dc26 (n i : ℕ) (hi : i < n + 2) :
    fc (n + 1) n i = SimplexCategory.δ (⟨i, hi⟩ : Fin (n + 2)) := by sorry

alias «GlobalTheory».«EZ».«fc_succ_eq_δ» := P2M_GlobalTheory_EZ_fc_succ_eq___846084a4dc26
