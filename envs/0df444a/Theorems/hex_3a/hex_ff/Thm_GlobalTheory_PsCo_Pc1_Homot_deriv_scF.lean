-- Prove2me | Theorems.hex_3a.hex_ff.Thm_GlobalTheory_PsCo_Pc1_Homot_deriv_scF
-- name    : GlobalTheory.PsCo.Pc1.Homot.deriv_scF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:57.344758+00:00
-- url     : https://prove2.me/theorems/3affb403-346e-5670-88ee-165e5b685555
-- title:
--   Homot: deriv sc F
-- statement:
--   The Homot construction uses the deriv sc F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffIter.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffIter.lean#L22-L28

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledKoszulTestFamilyHasDerivAtScaleStatement
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothEventuallyZeroCutoffIntervalIntegralDeriStatement
import Definitions.hex_e7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationDerivCutoffPolynomialMemUnitarySpanStatement
import Definitions.hex_66.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffIter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open scoped ContDiff
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.Homot

theorem GlobalTheory.PsCo.Pc1.Homot.deriv_scF {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (j : ℕ) (s y : ℝ) : deriv (scF G j s) y = scF G (j + 1) s y := by sorry
