-- Prove2me | Theorems.hex_1f.hex_75.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_v_cornerU_conj
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.v_cornerU_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:24.959892+00:00
-- url     : https://prove2.me/theorems/1f755009-a602-5512-a84f-3c96f4b4db2c
-- title:
--   Weyl Unipotent Shell: v corner U conj
-- statement:
--   The Weyl Unipotent Shell construction uses the v corner U conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDiagonalConjLastSimpleReflectionCell.lean#L52-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDiagonalConjLastSimpleReflectionCell.lean#L52-L69

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_0c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureUniqueSigmaCompactNormalisedCompactOpStatement
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroupStatement
import Definitions.hex_47.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitaryStatement
import Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCell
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
open GlobalTheory
open GlobalTheory.WeylCell
open GlobalTheory.WeylCell.WeylUnipotentShell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.WeylCell.WeylUnipotentShell.v_cornerU_conj {σ : L →+* L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) {n : ℕ} (k : Fin (n / 2))
    (t : GU σ n) (ht : ∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) (u : GU σ n) :
    Valued.v (cornerU k (t⁻¹ * u * t)) =
      WithZero.exp (2 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) *
        Valued.v (cornerU k u) := by sorry
