-- Prove2me | Theorems.hex_0d.hex_7a.Thm_GlobalTheory_LFun_SatCoef_cellSum_dosetInd
-- name    : GlobalTheory.LFun.SatCoef.cellSum_dosetInd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:46:39.322617+00:00
-- url     : https://prove2.me/theorems/0d7a17a2-2d82-5f69-a137-81bd82c9657c
-- title:
--   Sat Coef: cell Sum doset Ind
-- statement:
--   The Sat Coef construction uses the cell Sum doset Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitarySatakeTransformIsLaurentPolynomial.lean#L44-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitarySatakeTransformIsLaurentPolynomial.lean#L44-L76

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SatCoef
open GlobalTheory.InertThetaCompare
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}

theorem GlobalTheory.LFun.SatCoef.cellSum_dosetInd (hU : IsUnramInv ϖ σ q) (t : GU σ n) (ε : Fin (n / 2) → ℤ)
    (ht : ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = tMat ϖ n (n / 2) ε) :
    cellSum ϖ (dosetInd ℂ (KU σ n) t) ε ≠ 0 := by sorry
