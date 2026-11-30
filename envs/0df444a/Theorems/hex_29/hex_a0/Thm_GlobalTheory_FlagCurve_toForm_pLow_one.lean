-- Prove2me | Theorems.hex_29.hex_a0.Thm_GlobalTheory_FlagCurve_toForm_pLow_one
-- name    : GlobalTheory.FlagCurve.toForm_pLow_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:08:59.418146+00:00
-- url     : https://prove2.me/theorems/29a08033-b4fe-51b2-9b3e-38d6c6d498d7
-- title:
--   Flag Curve: to Form p Low one
-- statement:
--   The Flag Curve construction uses the to Form p Low one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormLowPolyEqNegSumCrossing.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormLowPolyEqNegSumCrossing.lean#L9-L44

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurve

theorem GlobalTheory.FlagCurve.toForm_pLow_one (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι) :
    (toForm (pLow j τ 1 : Pol ι N) : FormPol ι N) =
      -∑ s ∈ (crSet ι N j).filter (fun s => s.1 = τ), X s := by sorry
