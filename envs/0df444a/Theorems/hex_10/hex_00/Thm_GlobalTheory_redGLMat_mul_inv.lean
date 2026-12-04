-- Prove2me | Theorems.hex_10.hex_00.Thm_GlobalTheory_redGLMat_mul_inv
-- name    : GlobalTheory.redGLMat_mul_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:38:43.642168+00:00
-- url     : https://prove2.me/theorems/1000d912-c40e-533a-8f2d-a7f0ecaa0bf0
-- title:
--   Global Theory: red GLMat mul inv
-- statement:
--   The Global Theory construction uses the red GLMat mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L68-L76

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}

theorem GlobalTheory.redGLMat_mul_inv (P : HeightOneSpectrum (𝓞 E)) (κ κ' : Sp E n ≃ₗ[E] Sp E n)
    (hκ : κ ∈ GLint E n P) (hκ' : κ' ∈ GLint E n P) (h : ∀ x, κ (κ' x) = x) :
    redGLMat P κ * redGLMat P κ' = 1 := by sorry
