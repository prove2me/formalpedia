-- Prove2me | Theorems.hex_20.hex_d7.Thm_GlobalTheory_CompanionTheory_FcConcT_cls_om
-- name    : GlobalTheory.CompanionTheory.FcConcT.cls_om
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:20:33.885056+00:00
-- url     : https://prove2.me/theorems/20d7b798-353b-5698-bf1b-b5435e4b576b
-- title:
--   Fc Conc T: cls om
-- statement:
--   The Fc Conc T construction uses the cls om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L156-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L156-L168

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

theorem GlobalTheory.CompanionTheory.FcConcT.cls_om (hOm : OmFormula) {f : Mat n → V} (hf : Sob μ f) :
    cls μ (Om f) = ∑ a, ∑ c, (cls μ (Rw (pw true a c) f) - cls μ (Rw (pw false a c) f)) := by sorry
