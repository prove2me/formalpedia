-- Prove2me | Theorems.hex_3b.hex_c0.Thm_GlobalTheory_T_continuous_right_partial_fourier
-- name    : GlobalTheory.T.continuous_right_partial_fourier
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:02.987524+00:00
-- url     : https://prove2.me/theorems/3bc0bfd3-7793-5d9f-af8a-213801ef3d61
-- title:
--   T: continuous right partial fourier
-- statement:
--   The T construction uses the continuous right partial fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRightPartialFourierStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRightPartialFourierStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ea.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRightPartialFourier
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_09.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRightPartialFourierStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_right_partial_fourier : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ Φ ∈ LFS.SB F, ∀ h : GL (Fin 2) F, Continuous fun z : GL (Fin 2) F => Rpart ψ (Pf Φ h z) := by sorry
