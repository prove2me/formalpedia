-- Prove2me | Theorems.hex_44.hex_45.Thm_GlobalTheory_PsCo_Pc1_Homot_scF_cont
-- name    : GlobalTheory.PsCo.Pc1.Homot.scF_cont
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:05.899045+00:00
-- url     : https://prove2.me/theorems/444589f0-c72a-4ef4-a6c5-272366b929fa
-- title:
--   Homot: sc F cont
-- statement:
--   The Homot construction uses the sc F cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffIter.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffIter.lean#L41-L42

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

theorem GlobalTheory.PsCo.Pc1.Homot.scF_cont {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (j : ℕ) (y : ℝ) : Continuous fun s => scF G j s y := by sorry
