-- Prove2me | Theorems.hex_24.hex_e6.Thm_GlobalTheory_T_exists_ne_zero_isNilpotent_mul_finite_inf_fg_ideals
-- name    : GlobalTheory.T.exists_ne_zero_isNilpotent_mul_finite_inf_fg_ideals
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:54.161699+00:00
-- url     : https://prove2.me/theorems/24e641ba-7cac-5579-a08f-105d7ec2befb
-- title:
--   T: exists ne zero is Nilpotent mul finite inf fg ideals
-- statement:
--   The T construction uses the exists ne zero is Nilpotent mul finite inf fg ideals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroIsNilpotentMulFiniteInfFgIdealsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroIsNilpotentMulFiniteInfFgIdealsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_94.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroIsNilpotentMulFiniteInfFgIdeals
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_03.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroIsNilpotentMulFiniteInfFgIdealsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ne_zero_isNilpotent_mul_finite_inf_fg_ideals : ∀ (D E : Type) [CommRing D] [IsDomain D] [CommRing E] [Algebra D E] (ι : Type) (X : Finset ι) (P : ι → Ideal E), (∀ i ∈ X, (P i).FG) → (∀ Q : Ideal E, Q.IsPrime → Q.comap (algebraMap D E) = ⊥ → (⨅ i ∈ X, P i) ≤ Q) → ∃ s : D, s ≠ 0 ∧ ∀ y ∈ (⨅ i ∈ X, P i), IsNilpotent (algebraMap D E s * y) := by sorry
