-- Prove2me | Theorems.hex_19.hex_2e.Thm_GlobalTheory_Mean4_WholeShift_degFl_neg_lamA_mul
-- name    : GlobalTheory.Mean4.WholeShift.degFl_neg_lamA_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:51:03.09875+00:00
-- url     : https://prove2.me/theorems/192e8e65-a49a-5a43-9861-7f8535929c57
-- title:
--   Whole Shift: deg Fl neg lam A mul
-- statement:
--   The Whole Shift construction uses the deg Fl neg lam A mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClIsHomogeneous.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClIsHomogeneous.lean#L22-L30

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_b0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.WholeShift
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.Mean4.WholeShift.degFl_neg_lamA_mul (j : ℕ) (Q : Pol ι N) :
    degFl ι N (-lamA ι N j * Q) = 2 * ∑ τ : ι, degFl ι N (pLow j τ 1 * Q) := by sorry
