-- Prove2me | Theorems.hex_20.hex_1c.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_mem_KU_of_int
-- name    : GlobalTheory.WeylCell.U21HeisenbergElement.mem_KU_of_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:46.549837+00:00
-- url     : https://prove2.me/theorems/201c5b30-f8f4-54b7-9f4a-bb52370d0136
-- title:
--   U21 Heisenberg Element: mem KU of int
-- statement:
--   The U21 Heisenberg Element construction uses the mem KU of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L106-L112

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.WeylCell.U21HeisenbergElement.mem_KU_of_int {σ : L →+* L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) {n : ℕ} (g : GU σ n)
    (hg : ∀ s t, Valued.v (((g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) s t) ≤ 1) : g ∈ KU σ n := by sorry
