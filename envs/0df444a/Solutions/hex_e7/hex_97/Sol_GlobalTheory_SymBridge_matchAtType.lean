-- Prove2me | solution 1 for GlobalTheory.SymBridge.matchAtType
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:13.48879+00:00
-- url     : https://prove2.me/submissions/b427e999-ded4-4ccd-a7f1-efd9fb7f8e95

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_c8.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatumStatement
import Definitions.hex_c7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrimeStatement
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepDatumCompletionEqColumnTestFunctionStatement
import Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatchAtType
import Theorems.hex_34.hex_2f.Thm_GlobalTheory_T_identityCoset_entry_proportional_columnDatum
import Theorems.hex_64.hex_4b.Thm_GlobalTheory_T_psiDatum_agree_columnDatum_at_typePrime
import Theorems.hex_9c.hex_b5.Thm_GlobalTheory_T_stepDatum_completion_eq_columnTestFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymBridge
theorem solution : MatchAtType := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P k _ _ _ _ ι s S _ _ ν hν h
  exact ⟨GlobalTheory.T.identityCoset_entry_proportional_columnDatum X Pr R Ch sel S₀ mu cst σ₀ P k ι s S ν hν h,
    GlobalTheory.T.psiDatum_agree_columnDatum_at_typePrime X Pr R Ch sel S₀ mu cst σ₀ P k ι s S ν hν h,
    GlobalTheory.T.stepDatum_completion_eq_columnTestFunction X Pr R Ch sel S₀ mu cst σ₀ P k ι s S ν hν h⟩
