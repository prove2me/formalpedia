-- Prove2me | Theorems.hex_10.hex_8b.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_gelT_eq_gel
-- name    : GlobalTheory.CompanionTheory.WaveMult.WaveSymm.gelT_eq_gel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:30:24.600542+00:00
-- url     : https://prove2.me/theorems/108b316d-e1f3-5c9a-87bc-abc6913385c6
-- title:
--   Wave Symm: gel T eq gel
-- statement:
--   The Wave Symm construction uses the gel T eq gel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L294-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L294-L300

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_50.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry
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
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveSymm
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveMult.WaveSymm.gelT_eq_gel (s : Bool) (f : Mat n → V) : gelT s 2 f = gel s 2 f := by sorry
