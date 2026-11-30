-- Prove2me | Theorems.hex_2d.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TrivialParameterBound_trivial_hyp
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.trivial_hyp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:01:20.342114+00:00
-- url     : https://prove2.me/theorems/2d4b886e-7fa0-518b-b08e-a150bf95875d
-- title:
--   Trivial Parameter Bound: trivial hyp
-- statement:
--   The Trivial Parameter Bound construction uses the trivial hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TrivialParameterBound.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TrivialParameterBound.lean#L34-L51

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound
open Formalism.UG GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.LFun

theorem GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.trivial_hyp {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L}
    {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (hq : q ≠ 0) (n : ℕ) :
    IsIrrSmooth (charRep (1 : GU σ n →* ℂˣ)) ∧ IsUnitarisable (charRep (1 : GU σ n →* ℂˣ)) ∧
      HasSatU ϖ q (charRep (1 : GU σ n →* ℂˣ)) (trivParam q n hq) := by sorry
