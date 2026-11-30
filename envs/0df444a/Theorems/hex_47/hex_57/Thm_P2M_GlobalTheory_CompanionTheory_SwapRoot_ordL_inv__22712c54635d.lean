-- Prove2me | Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_SwapRoot_ordL_inv__22712c54635d
-- name    : P2M_GlobalTheory_CompanionTheory_SwapRoot_ordL_inv__22712c54635d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:18:36.59484+00:00
-- url     : https://prove2.me/theorems/47577d0b-fd4c-5cc6-ac77-c0589d1d3b0d
-- title:
--   P2 M Global Theory Companion Theory Swap Root ord L inv  22712c54635d: P2 M Global Theory Companion Theory Swap Root ord L inv  22712c54635d
-- statement:
--   The P2 M Global Theory Companion Theory Swap Root ord L inv  22712c54635d construction uses the P2 M Global Theory Companion Theory Swap Root ord L inv  22712c54635d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L362-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L362-L366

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
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SwapRoot_ordL_inv__22712c54635d {x : L} (hx : x ≠ 0) : ordL x⁻¹ = -ordL x := by sorry

alias «GlobalTheory».«CompanionTheory».«SwapRoot».«ordL_inv'» := P2M_GlobalTheory_CompanionTheory_SwapRoot_ordL_inv__22712c54635d
