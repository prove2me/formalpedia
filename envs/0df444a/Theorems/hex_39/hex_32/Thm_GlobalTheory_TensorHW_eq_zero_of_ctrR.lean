-- Prove2me | Theorems.hex_39.hex_32.Thm_GlobalTheory_TensorHW_eq_zero_of_ctrR
-- name    : GlobalTheory.TensorHW.eq_zero_of_ctrR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:01:51.829299+00:00
-- url     : https://prove2.me/theorems/3932dbba-df5d-462a-bc1b-772fefa8d6e1
-- title:
--   Tensor HW: eq zero of ctr R
-- statement:
--   The Tensor HW construction uses the eq zero of ctr R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L268-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L268-L285

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

theorem GlobalTheory.TensorHW.eq_zero_of_ctrR [FiniteDimensional ℂ V₂] (u : TensorProduct ℂ V₁ V₂)
    (h : ∀ ψ : V₂ →ₗ[ℂ] ℂ, ctrR ψ u = 0) : u = 0 := by sorry
