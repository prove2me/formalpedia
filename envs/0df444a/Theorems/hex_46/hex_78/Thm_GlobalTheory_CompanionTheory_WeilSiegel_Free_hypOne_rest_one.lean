-- Prove2me | Theorems.hex_46.hex_78.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_hypOne_rest_one
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_rest_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:41:24.806961+00:00
-- url     : https://prove2.me/theorems/4678dd4e-f405-5482-a63f-cc93d019c115
-- title:
--   Free: hyp One rest one
-- statement:
--   The Free construction uses the hyp One rest one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L24-L24

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {K : Type} [Zero K] [One K] {M : ℕ} (A : Matrix (Fin M) (Fin M) K)

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_rest_one (i : Fin M) : hypOne A i.succ.succ 1 = 0 := by sorry
