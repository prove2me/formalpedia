-- Prove2me | Theorems.hex_30.hex_41.Thm_GlobalTheory_KFixIrr_EvenStepTens_pure
-- name    : GlobalTheory.KFixIrr.EvenStepTens.pure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:56.657493+00:00
-- url     : https://prove2.me/theorems/3041ba19-f5da-5355-99ea-88514912a62e
-- title:
--   Even Step Tens: pure
-- statement:
--   The Even Step Tens construction uses the pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L143-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L143-L158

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

theorem GlobalTheory.KFixIrr.EvenStepTens.pure (c : ι → ℚ) (m : ℕ) (d : ι → ℕ) (hd : ∑ w, d w ≤ m) (g₀ : ι → Formalism.BasicNotions.TH.Pol P Q R S)
    (hg₀ : ∀ w, g₀ w ≠ 0 ∧ g₀ w ∈ homog (Ln P Q R S) (d w) ∧ g₀ w ∈ chiOne P Q R S (c w))
    (g : ι → Formalism.BasicNotions.TH.Pol P Q R S) (hg : ∀ w, g w ∈ chiOne P Q R S (c w))
    (hgd : ∑ w, (g w).totalDegree ≤ m + 2) :
    PiTensorProduct.tprod ℂ g ∈ tgt ι P Q R S c m := by sorry
