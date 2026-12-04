-- Prove2me | Theorems.hex_3e.hex_35.Thm_GlobalTheory_T_exists_compatible_pDivGroup_level_coordinates
-- name    : GlobalTheory.T.exists_compatible_pDivGroup_level_coordinates
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:41:17.169956+00:00
-- url     : https://prove2.me/theorems/3e35928c-db8a-5c8e-a545-c846a76172c9
-- title:
--   T: exists compatible p Div Group level coordinates
-- statement:
--   The T construction uses the exists compatible p Div Group level coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatiblePDivGroupLevelCoordinatesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatiblePDivGroupLevelCoordinatesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_94.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatiblePDivGroupLevelCoordinates
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_f5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatiblePDivGroupLevelCoordinatesStatement
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDivGroup
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_compatible_pDivGroup_level_coordinates : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ G : PDivGroup p O, ∃ (d : ℕ) (x : ∀ n, Fin d → G.A n), (∀ n i, Coalgebra.counit (R := O) (x n i) = 0) ∧ (∀ n i, G.res n (x (n + 1) i) = x n i) ∧ (∀ n, Submodule.span O (Set.range fun i => PDiv.dUnit O (x n i)) = ⊤) ∧ ∀ n, ∃ l : Fin d → (PDiv.Cot O (G.A n) →ₗ[O] O ⧸ Ideal.span {(p : O) ^ n}), ∀ i j, l i (PDiv.dUnit O (x n j)) = if i = j then 1 else 0 := by sorry
