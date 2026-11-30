-- Prove2me | Theorems.hex_28.hex_1b.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_transl
-- name    : GlobalTheory.CompanionTheory.FcConcT.sob_transl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:24:12.134574+00:00
-- url     : https://prove2.me/theorems/281b03dd-71ad-4b00-98c6-49fe77315bb2
-- title:
--   Fc Conc T: sob transl
-- statement:
--   The Fc Conc T construction uses the sob transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L308-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L308-L312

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

theorem GlobalTheory.CompanionTheory.FcConcT.sob_transl (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (h : G n)
    {f : Mat n → V} (hf : Sob μ f) :
    Sob μ (fun y => f (y * h.val)) ∧
      ∀ g ∈ GLs n, Om (fun y => f (y * h.val)) g = Om f (g * h.val) := by sorry
