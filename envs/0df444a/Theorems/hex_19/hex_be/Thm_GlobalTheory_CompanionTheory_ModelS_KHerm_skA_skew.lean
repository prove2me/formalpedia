-- Prove2me | Theorems.hex_19.hex_be.Thm_GlobalTheory_CompanionTheory_ModelS_KHerm_skA_skew
-- name    : GlobalTheory.CompanionTheory.ModelS.KHerm.skA_skew
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:23:01.807252+00:00
-- url     : https://prove2.me/theorems/19be7266-f099-5d85-993a-2406683e3dfa
-- title:
--   KHerm: sk A skew
-- statement:
--   The KHerm construction uses the sk A skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KActionSkewAdjointL2.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KActionSkewAdjointL2.lean#L22-L25

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_91.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KActionSkewAdjointL2
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.KHerm
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.KHerm.skA_skew (a b : Fin n) : (skA a b)ᴴ = -skA a b := by sorry
