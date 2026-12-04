-- Prove2me | Theorems.hex_05.hex_5e.Thm_GlobalTheory_KFixIrr_EvenStepTens_plusPart_mem
-- name    : GlobalTheory.KFixIrr.EvenStepTens.plusPart_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:56.501335+00:00
-- url     : https://prove2.me/theorems/055e5e79-2616-55f3-951c-1c0f4aa0e660
-- title:
--   Even Step Tens: plus Part mem
-- statement:
--   The Even Step Tens construction uses the plus Part mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L54-L57

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.EvenStepTens.plusPart_mem (Z : Mat R S) (hZ : IsPC Z) (k : ℕ) (g : Formalism.BasicNotions.TH.Pol P Q R S)
    (hg : g ∈ homog (Ln P Q R S) k) : plusPart (fockAct2 P Q R S Z) g ∈ homog (Ln P Q R S) (k + 2) := by sorry
