-- Prove2me | Theorems.hex_08.hex_12.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_torsion_not_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.CocBound.torsion_not_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:55.519052+00:00
-- url     : https://prove2.me/theorems/081249b0-131a-5c39-89f9-a950ad20becd
-- title:
--   Coc Bound: torsion not mem
-- statement:
--   The Coc Bound construction uses the torsion not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCocyclesLeGamma1.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCocyclesLeGamma1.lean#L119-L122

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtensionStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCocyclesLeGamma1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound

theorem GlobalTheory.HeckeFamilyMatrices.CocBound.torsion_not_mem (N : ℕ) (hN : 5 ≤ N) (x : SL(2, ℤ)) (k : ℕ) (hk : 0 < k) :
    (k < 4 → x * ModularGroup.S ^ k * x⁻¹ ∉ CongruenceSubgroup.Gamma1 N) ∧
      (k < 6 → x * (ModularGroup.S * ModularGroup.T) ^ k * x⁻¹ ∉ CongruenceSubgroup.Gamma1 N) := by sorry
