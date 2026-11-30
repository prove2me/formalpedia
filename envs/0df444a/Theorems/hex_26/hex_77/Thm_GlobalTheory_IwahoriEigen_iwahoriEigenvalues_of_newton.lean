-- Prove2me | Theorems.hex_26.hex_77.Thm_GlobalTheory_IwahoriEigen_iwahoriEigenvalues_of_newton
-- name    : GlobalTheory.IwahoriEigen.iwahoriEigenvalues_of_newton
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:05:31.886112+00:00
-- url     : https://prove2.me/theorems/26772b2d-f48c-5f08-b91b-7b1e5d8aa363
-- title:
--   Iwahori Eigen: iwahori Eigenvalues of newton
-- statement:
--   The Iwahori Eigen construction uses the iwahori Eigenvalues of newton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L300-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L300-L377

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
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup WithZero

theorem GlobalTheory.IwahoriEigen.iwahoriEigenvalues_of_newton (hN : Formalism.PacketSums.IwahoriNewton) : IwahoriEigenvalues := by sorry
