-- Prove2me | Theorems.hex_29.hex_d1.Thm_GlobalTheory_FlagHook_KapFormula_iter_pderiv_hookR
-- name    : GlobalTheory.FlagHook.KapFormula.iter_pderiv_hookR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:50:56.759514+00:00
-- url     : https://prove2.me/theorems/29d13236-4dc1-51b5-abb5-0d49433363b6
-- title:
--   Kap Formula: iter pderiv hook R
-- statement:
--   The Kap Formula construction uses the iter pderiv hook R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L71-L82

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula

theorem GlobalTheory.FlagHook.KapFormula.iter_pderiv_hookR (N k m : ℕ) (i : Fin N) (v : Fin N → ℝ) :
    eval v ((pderiv i)^[m] (hookR N k))
      = ∑ r ∈ range k, (-1 : ℝ) ^ r * eval v ((pderiv i)^[m] (detE (hookRho N k r))) := by sorry
