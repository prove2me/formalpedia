-- Prove2me | Theorems.hex_20.hex_dd.Thm_GlobalTheory_IwahoriEigen_isUnit_diag
-- name    : GlobalTheory.IwahoriEigen.isUnit_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:05:25.050864+00:00
-- url     : https://prove2.me/theorems/20dd8b9a-2f67-54c4-bcf6-172d8f749071
-- title:
--   Iwahori Eigen: is Unit diag
-- statement:
--   The Iwahori Eigen construction uses the is Unit diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L277-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L277-L294

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.IwahoriEigen
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup Filter Topology WithZero
variable {F : Type} [Field F] [Valued F ℤᵐ⁰]

theorem GlobalTheory.IwahoriEigen.isUnit_diag {r : ℕ} (g : GL (Fin r) (Int F)) (hg : g ∈ iwahoriInt F r) (i : Fin r) :
    IsUnit ((g : Matrix (Fin r) (Fin r) (Int F)) i i) := by sorry
