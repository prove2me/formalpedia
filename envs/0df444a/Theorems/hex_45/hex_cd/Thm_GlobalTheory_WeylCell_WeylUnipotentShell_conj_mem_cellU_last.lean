-- Prove2me | Theorems.hex_45.hex_cd.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_conj_mem_cellU_last
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.conj_mem_cellU_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:53:13.2307+00:00
-- url     : https://prove2.me/theorems/45cd1639-575e-5272-98ec-26d185facfc5
-- title:
--   Weyl Unipotent Shell: conj mem cell U last
-- statement:
--   The Weyl Unipotent Shell construction uses the conj mem cell U last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDiagonalConjLastSimpleReflectionCell.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDiagonalConjLastSimpleReflectionCell.lean#L71-L82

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

theorem GlobalTheory.WeylCell.WeylUnipotentShell.conj_mem_cellU_last [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q)
    {n : ℕ} {k : Fin (n / 2)} (hk : ¬ k.val + 1 < n / 2) (hn : ¬ Even n)
    {y : GU σ n} (hy : y ∈ KU σ n) (hw : IsWeylRep (simpleU k) (y : GL (Fin n) L))
    (t : GU σ n) (ht : ∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0)
    (u : GU σ n) (hu : u ∈ cellU y) : t⁻¹ * u * t ∈ cellU y := by sorry
