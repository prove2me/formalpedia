-- Prove2me | Theorems.hex_2e.hex_e7.Thm_GlobalTheory_T_exists_rep_realising_char_of_multiplicity_one
-- name    : GlobalTheory.T.exists_rep_realising_char_of_multiplicity_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:31:00.905016+00:00
-- url     : https://prove2.me/theorems/2ee7364e-5a21-5f1e-b97f-4edef3afaebb
-- title:
--   T: exists rep realising char of multiplicity one
-- statement:
--   The T construction uses the exists rep realising char of multiplicity one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepRealisingCharOfMultiplicityOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepRealisingCharOfMultiplicityOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepRealisingCharOfMultiplicityOne
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_5b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepRealisingCharOfMultiplicityOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rep_realising_char_of_multiplicity_one : ∀ (K : Type) [Field K] [CharZero K] (G : Type) [Group G] [Fintype G] (χ : G → K), IsAbsIrrChar χ → ∀ (P : Subgroup G) [Fintype P] (ψ : P →* Kˣ), ∑ h : P, χ (h : G) * (((ψ h)⁻¹ : Kˣ) : K) = (Fintype.card P : K) → ∃ (n : ℕ) (τ : Representation K G (Fin n → K)), 0 < n ∧ Function.Surjective τ.asAlgebraHom ∧ ∀ g, LinearMap.trace K (Fin n → K) (τ g) = χ g := by sorry
