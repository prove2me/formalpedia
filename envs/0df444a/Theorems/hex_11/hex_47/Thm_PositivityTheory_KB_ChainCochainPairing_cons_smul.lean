-- Prove2me | Theorems.hex_11.hex_47.Thm_PositivityTheory_KB_ChainCochainPairing_cons_smul
-- name    : PositivityTheory.KB.ChainCochainPairing.cons_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:34:25.6218+00:00
-- url     : https://prove2.me/theorems/11473e82-e309-4d62-9403-7fb0492cc34a
-- title:
--   Chain Cochain Pairing: cons smul
-- statement:
--   The Chain Cochain Pairing construction uses the cons smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L30-L33

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}

theorem PositivityTheory.KB.ChainCochainPairing.cons_smul {H : Type} [Monoid H] [MulAction H Y] {n : ℕ} (h : H) (v : Y) (x : Fin n → Y) :
    (Fin.cons (h • v) (fun j => h • x j) : Fin (n + 1) → Y) = fun j => h • (Fin.cons v x : Fin (n + 1) → Y) j := by sorry
