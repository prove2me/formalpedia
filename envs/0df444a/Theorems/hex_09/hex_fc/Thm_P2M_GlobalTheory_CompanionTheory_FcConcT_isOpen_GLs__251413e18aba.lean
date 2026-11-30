-- Prove2me | Theorems.hex_09.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_isOpen_GLs__251413e18aba
-- name    : P2M_GlobalTheory_CompanionTheory_FcConcT_isOpen_GLs__251413e18aba
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:17.603962+00:00
-- url     : https://prove2.me/theorems/09fcb6db-0d64-529f-b75e-2fca92ec63d4
-- title:
--   P2 M Global Theory Companion Theory Fc Conc T is Open GLs  251413e18aba: P2 M Global Theory Companion Theory Fc Conc T is Open GLs  251413e18aba
-- statement:
--   The P2 M Global Theory Companion Theory Fc Conc T is Open GLs  251413e18aba construction uses the P2 M Global Theory Companion Theory Fc Conc T is Open GLs  251413e18aba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L95-L97

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
omit [MeasurableSpace (G n)] [BorelSpace (G n)]

theorem P2M_GlobalTheory_CompanionTheory_FcConcT_isOpen_GLs__251413e18aba : IsOpen (GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«FcConcT».«isOpen_GLs'» := P2M_GlobalTheory_CompanionTheory_FcConcT_isOpen_GLs__251413e18aba
