-- Prove2me | Theorems.hex_07.hex_c4.Thm_GlobalTheory_InvPairingTensor_exists_finiteDimensional_kill
-- name    : GlobalTheory.InvPairingTensor.exists_finiteDimensional_kill
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:37.581639+00:00
-- url     : https://prove2.me/theorems/07c445f2-abc7-54b8-a8c3-8893eb6e5872
-- title:
--   Inv Pairing Tensor: exists finite Dimensional kill
-- statement:
--   The Inv Pairing Tensor construction uses the exists finite Dimensional kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteDimensionalKill.lean#L107-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteDimensionalKill.lean#L107-L168

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairing
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta GlobalTheory.PairingTensor Matrix
open GlobalTheory GlobalTheory.InvPairingTensor
variable {p q : ℕ}

theorem GlobalTheory.InvPairingTensor.exists_finiteDimensional_kill {r s : ℕ} {T₂ : GrpData r s} (R₂ : DSRep T₂)
    (hA : AdmGK R₂.HK) {N : Type} [AddCommGroup N] [Module ℂ N]
    (B : Pol p q r s →ₗ[ℂ] R₂.HK.V →ₛₗ[starRingEnd ℂ] N)
    (hB : ∀ Z ∈ upq r s, ∀ P y, B (fockAct2 p q r s Z P) y + B P (R₂.HK.act Z y) = 0)
    (P : Pol p q r s) :
    ∃ E : Submodule ℂ R₂.HK.V, FiniteDimensional ℂ E ∧
      ∀ y, (∀ x ∈ E, inner ℂ (R₂.ι y) (R₂.ι x) = 0) → B P y = 0 := by sorry
