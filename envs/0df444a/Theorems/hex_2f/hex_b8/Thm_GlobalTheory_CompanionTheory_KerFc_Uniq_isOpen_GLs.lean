-- Prove2me | Theorems.hex_2f.hex_b8.Thm_GlobalTheory_CompanionTheory_KerFc_Uniq_isOpen_GLs
-- name    : GlobalTheory.CompanionTheory.KerFc.Uniq.isOpen_GLs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:22:40.522549+00:00
-- url     : https://prove2.me/theorems/2fb89113-6319-5ce2-912c-7e08b738f1e3
-- title:
--   Uniq: is Open GLs
-- statement:
--   The Uniq construction uses the is Open GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveUniqueness.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveUniqueness.lean#L20-L23

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_c0.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.KerFc.Uniq
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KerFc.Uniq.isOpen_GLs : IsOpen (GLs n) := by sorry
