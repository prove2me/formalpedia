-- Prove2me | Theorems.hex_2f.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_SwapFactor_ordL_neg__3e247702471d
-- name    : P2M_GlobalTheory_CompanionTheory_SwapFactor_ordL_neg__3e247702471d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:08.968209+00:00
-- url     : https://prove2.me/theorems/2f11a7e6-da16-5067-97c9-80c5e4066c83
-- title:
--   P2 M Global Theory Companion Theory Swap Factor ord L neg  3e247702471d: P2 M Global Theory Companion Theory Swap Factor ord L neg  3e247702471d
-- statement:
--   The P2 M Global Theory Companion Theory Swap Factor ord L neg  3e247702471d construction uses the P2 M Global Theory Companion Theory Swap Factor ord L neg  3e247702471d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionRootBorelDecomp.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionRootBorelDecomp.lean#L52-L56

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_8d.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionRootBorelDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapFactor
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {σ : L →+* L}

theorem P2M_GlobalTheory_CompanionTheory_SwapFactor_ordL_neg__3e247702471d (x : L) (hx : x ≠ 0) : ordL (-x) = ordL x := by sorry

alias «GlobalTheory».«CompanionTheory».«SwapFactor».«ordL_neg'» := P2M_GlobalTheory_CompanionTheory_SwapFactor_ordL_neg__3e247702471d
