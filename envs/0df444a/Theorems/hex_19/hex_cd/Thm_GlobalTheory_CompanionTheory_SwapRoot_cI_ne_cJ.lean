-- Prove2me | Theorems.hex_19.hex_cd.Thm_GlobalTheory_CompanionTheory_SwapRoot_cI_ne_cJ
-- name    : GlobalTheory.CompanionTheory.SwapRoot.cI_ne_cJ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:16:08.99744+00:00
-- url     : https://prove2.me/theorems/19cdfa0a-7f1a-542c-a170-166156f6fd7c
-- title:
--   Swap Root: c I ne c J
-- statement:
--   The Swap Root construction uses the c I ne c J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L315-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L315-L320

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.cI_ne_cJ (a : ℕ) (h : 2 * (a + 2) ≤ n) (p r : Fin 2) : cI n a h p ≠ cJ n a h r := by sorry
