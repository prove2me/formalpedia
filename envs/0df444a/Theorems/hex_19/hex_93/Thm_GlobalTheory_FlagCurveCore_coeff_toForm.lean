-- Prove2me | Theorems.hex_19.hex_93.Thm_GlobalTheory_FlagCurveCore_coeff_toForm
-- name    : GlobalTheory.FlagCurveCore.coeff_toForm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:13.359392+00:00
-- url     : https://prove2.me/theorems/199338dd-6647-54bc-b447-dbdab10a8f2c
-- title:
--   Flag Curve Core: coeff to Form
-- statement:
--   The Flag Curve Core construction uses the coeff to Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L284-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L284-L290

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagCurveCore.coeff_toForm (P : Pol ι N) (S : Finset (ι × Fin N × Fin N)) (hS : ∀ e ∈ S, e.2.1 < e.2.2) :
    coeff (mono S) (toForm P : FormPol ι N) = (-1) ^ S.card * apolar P (∏ e ∈ S, dif (ends e)) := by sorry
