-- Prove2me | Theorems.hex_03.hex_82.Thm_GlobalTheory_redGLMat_mulVec
-- name    : GlobalTheory.redGLMat_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:33.670792+00:00
-- url     : https://prove2.me/theorems/0382f071-4e69-5f15-b138-64247c60481e
-- title:
--   Global Theory: red GLMat mul Vec
-- statement:
--   The Global Theory construction uses the red GLMat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L49-L66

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

theorem GlobalTheory.redGLMat_mulVec (P : HeightOneSpectrum (𝓞 E)) (κ : Sp E n ≃ₗ[E] Sp E n)
    (hκ : κ ∈ GLint E n P) (x : Sp E n) (hx : x ∈ stdAt E n P) :
    redV P (κ x) = (redGLMat P κ).mulVec (redV P x) := by sorry
