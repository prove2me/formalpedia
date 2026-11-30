-- Prove2me | Theorems.hex_2a.hex_64.Thm_GlobalTheory_ColumnOrth_sum_char_one_mul_char
-- name    : GlobalTheory.ColumnOrth.sum_char_one_mul_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:28:45.020902+00:00
-- url     : https://prove2.me/theorems/2a64f15f-4997-4e2d-b17b-e3e764b1d64f
-- title:
--   Column Orth: sum char one mul char
-- statement:
--   The Column Orth construction uses the sum char one mul char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumIrrCharOneMulIrrCharColumnOrthogonality.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumIrrCharOneMulIrrCharColumnOrthogonality.lean#L24-L52

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
import Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.ColumnOrth
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem GlobalTheory.ColumnOrth.sum_char_one_mul_char (A : Finset (G → ℂ))
    (hA : ∀ ψ, ψ ∈ A ↔ ψ ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ) (g : G) :
    ∑ ψ ∈ A, ψ 1 * ψ g = if g = 1 then (Fintype.card G : ℂ) else 0 := by sorry
