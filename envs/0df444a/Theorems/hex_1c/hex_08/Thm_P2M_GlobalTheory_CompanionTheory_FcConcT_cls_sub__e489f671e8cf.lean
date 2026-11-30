-- Prove2me | Theorems.hex_1c.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sub__e489f671e8cf
-- name    : P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sub__e489f671e8cf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:11:49.625686+00:00
-- url     : https://prove2.me/theorems/1c084f97-6ff0-40c1-8434-687846292629
-- title:
--   P2 M Global Theory Companion Theory Fc Conc T cls sub  e489f671e8cf: P2 M Global Theory Companion Theory Fc Conc T cls sub  e489f671e8cf
-- statement:
--   The P2 M Global Theory Companion Theory Fc Conc T cls sub  e489f671e8cf construction uses the P2 M Global Theory Companion Theory Fc Conc T cls sub  e489f671e8cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L128-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L128-L134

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

theorem P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sub__e489f671e8cf {f f' : Mat n → V} (hf : MemLp (fun y : G n => f y.val) 2 μ)
    (hf' : MemLp (fun y : G n => f' y.val) 2 μ) :
    cls μ (fun g => f g - f' g) = cls μ f - cls μ f' := by sorry

alias «GlobalTheory».«CompanionTheory».«FcConcT».«cls_sub'» := P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sub__e489f671e8cf
