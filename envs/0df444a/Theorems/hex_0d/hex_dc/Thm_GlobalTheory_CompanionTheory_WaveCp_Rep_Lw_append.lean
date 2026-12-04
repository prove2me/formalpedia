-- Prove2me | Theorems.hex_0d.hex_dc.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_Lw_append
-- name    : GlobalTheory.CompanionTheory.WaveCp.Rep.Lw_append
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:56:18.209852+00:00
-- url     : https://prove2.me/theorems/0ddc7827-f604-53d7-a563-7432dc247053
-- title:
--   Rep: Lw append
-- statement:
--   The Rep construction uses the Lw append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeSqrtMulSum.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeSqrtMulSum.lean#L63-L64

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique
import Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveCp.Rep.Lw_append (w w' : List (Bool × Fin n × Fin n)) (f : Mat n → V) : Lw (w ++ w') f = Lw w (Lw w' f) := by sorry
