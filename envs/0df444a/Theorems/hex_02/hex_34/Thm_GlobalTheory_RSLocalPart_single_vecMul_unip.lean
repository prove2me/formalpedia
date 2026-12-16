-- Prove2me | Theorems.hex_02.hex_34.Thm_GlobalTheory_RSLocalPart_single_vecMul_unip
-- name    : GlobalTheory.RSLocalPart.single_vecMul_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:10:15.718849+00:00
-- url     : https://prove2.me/theorems/0234429a-f11e-5245-a5c2-6ab441b99391
-- title:
--   RSLocal Part: single vec Mul unip
-- statement:
--   The RSLocal Part construction uses the single vec Mul unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuous.lean#L307-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuous.lean#L307-L315

import Mathlib
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CellDec GlobalTheory.RSTheta GlobalTheory.ThetaPoisson
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
open scoped ComplexConjugate nonZeroDivisors ENNReal Pointwise ComplexOrder
open GlobalTheory GlobalTheory.RSLocalPart
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.RSLocalPart.single_vecMul_unip {ℓ : Fin a} (hℓ : ∀ i, i ≤ ℓ) {u : GA E a} (hu : u ∈ NA E a) (g : GA E a) :
    Pi.single ℓ 1 ᵥ* (u * g).val = Pi.single ℓ 1 ᵥ* g.val := by sorry
