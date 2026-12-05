-- Prove2me | Theorems.hex_11.hex_6a.Thm_GlobalTheory_JSW_RapidCoef_continuous_conj
-- name    : GlobalTheory.JSW.RapidCoef.continuous_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:48:25.081873+00:00
-- url     : https://prove2.me/theorems/116aef2a-1c38-5084-98cd-0a994276a474
-- title:
--   Rapid Coef: continuous conj
-- statement:
--   The Rapid Coef construction uses the continuous conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L30-L33

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.JSW.RapidCoef
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.JSW.RapidCoef.continuous_conj (M : Matrix (Fin a) (Fin a) (Cinf E)) :
    Continuous fun q : Lie E a × Lie E a => toL (Matrix.of q.1 * M * Matrix.of q.2) := by sorry
