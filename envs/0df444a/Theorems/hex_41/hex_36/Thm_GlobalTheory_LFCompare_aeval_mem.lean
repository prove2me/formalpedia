-- Prove2me | Theorems.hex_41.hex_36.Thm_GlobalTheory_LFCompare_aeval_mem
-- name    : GlobalTheory.LFCompare.aeval_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:56:33.422152+00:00
-- url     : https://prove2.me/theorems/413655af-3e7a-5d25-97c1-219eaa07b723
-- title:
--   LFCompare: aeval mem
-- statement:
--   The LFCompare construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L119-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L119-L136

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open Polynomial
variable (K : Type) [Field K] [CharZero K]
variable {K}

theorem GlobalTheory.LFCompare.aeval_mem {σ σ' ι : Type} [Fintype ι] (r : ℚ → σ → ι → K) (y : σ → ι → σ')
    (hr : ∀ x j, (fun s => r s x j) ∈ ratFn K) (P : MvPolynomial σ K) (ℓ : MvPolynomial σ' K →ₗ[K] K) :
    (fun s => ℓ (MvPolynomial.aeval (fun x => ∑ j, MvPolynomial.C (r s x j) * MvPolynomial.X (y x j)) P)) ∈
      ratFn K := by sorry
