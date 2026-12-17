-- Prove2me | Theorems.hex_17.hex_23.Thm_P2M_GlobalTheory_T_exists_dvr_localization_of_minimal_prime__3cc7afcb6f76
-- name    : P2M_GlobalTheory_T_exists_dvr_localization_of_minimal_prime__3cc7afcb6f76
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:52:10.951998+00:00
-- url     : https://prove2.me/theorems/172370e0-0dcf-5b19-be58-e29939db57b0
-- title:
--   P2 M Global Theory T exists dvr localization of minimal prime  3cc7afcb6f76: P2 M Global Theory T exists dvr localization of minimal prime  3cc7afcb6f76
-- statement:
--   The P2 M Global Theory T exists dvr localization of minimal prime  3cc7afcb6f76 construction uses the P2 M Global Theory T exists dvr localization of minimal prime  3cc7afcb6f76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrLocalizationOfMinimalPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrLocalizationOfMinimalPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_00.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLocalizationOfMinimalPrime
import Mathlib
import Definitions.hex_e4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLocalizationOfMinimalPrimeStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_dvr_localization_of_minimal_prime__3cc7afcb6f76 : ∀ {κ : Type} [Field κ] (R : Subring κ) [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R κ] (Q : Ideal R) [Q.IsPrime], Q ≠ ⊥ → (∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≤ Q → p = Q) → ∃ W : ValuationSubring κ, IsDiscreteValuationRing W ∧ (∀ r : R, (r : κ) ∈ W) ∧ (∀ r : R, r ∉ Q → (r : κ)⁻¹ ∈ W) ∧ (∀ r : R, r ∈ Q → r ≠ 0 → (r : κ)⁻¹ ∉ W) ∧ (∀ w ∈ W, ∃ b s : R, s ∉ Q ∧ w = b / s) := by sorry

alias «GlobalTheory».«T».«exists_dvr_localization_of_minimal_prime'» := P2M_GlobalTheory_T_exists_dvr_localization_of_minimal_prime__3cc7afcb6f76
