-- Prove2me | Theorems.hex_41.hex_50.Thm_GlobalTheory_T_congruence_units_basis_of_nbhds
-- name    : GlobalTheory.T.congruence_units_basis_of_nbhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:07:39.629282+00:00
-- url     : https://prove2.me/theorems/41507073-e78c-5b51-bb73-8e4a73418d52
-- title:
--   T: congruence units basis of nbhds
-- statement:
--   The T construction uses the congruence units basis of nbhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruenceUnitsBasisOfNbhdsStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruenceUnitsBasisOfNbhdsStatement.lean#L7-L11

import Mathlib
import Definitions.hex_b2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceUnitsBasisOfNbhds
import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_6c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceUnitsBasisOfNbhdsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.congruence_units_basis_of_nbhds : ∀ (L : Type) [Field L] [NumberField L],
    letI : Algebra (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L) := Algebra.TensorProduct.rightAlgebra
    letI : TopologicalSpace (AfE ℚ L) := moduleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L)
    ∀ V : Set (AfE ℚ L)ˣ, IsOpen V → (1 : (AfE ℚ L)ˣ) ∈ V → ∃ N : ℕ, 0 < N ∧ ∀ u ∈ congN ℚ L N, u ∈ V := by sorry
