-- Prove2me | Theorems.hex_10.hex_86.Thm_GlobalTheory_TensorHW_exists_dual
-- name    : GlobalTheory.TensorHW.exists_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:30:21.543731+00:00
-- url     : https://prove2.me/theorems/108669cc-d721-54e7-b5ec-461dfff466f8
-- title:
--   Tensor HW: exists dual
-- statement:
--   The Tensor HW construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L141-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L141-L207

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

theorem GlobalTheory.TensorHW.exists_dual {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct act) {μ : Ix p q → ℚ} {v : V}
    (hv : IsHW act μ v) (hirr : ∀ W, KStable act W → W = ⊥ ∨ W = ⊤) :
    ∃ φ : V →ₗ[ℂ] ℂ, φ v ≠ 0 ∧ (∀ a y, φ (act (Eab a a) y) = ((μ a : ℚ) : ℂ) * φ y) ∧
      ∀ a b, posC a b → ∀ y, φ (act (Eab b a) y) = 0 := by sorry
