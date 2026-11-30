-- Prove2me | Theorems.hex_45.hex_28.Thm_GlobalTheory_IwahoriEigen_pow_dvd_iff
-- name    : GlobalTheory.IwahoriEigen.pow_dvd_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:05:18.058639+00:00
-- url     : https://prove2.me/theorems/4528eb88-a390-40df-abe3-ba994453c6d9
-- title:
--   Iwahori Eigen: pow dvd iff
-- statement:
--   The Iwahori Eigen construction uses the pow dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L211-L215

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

theorem GlobalTheory.IwahoriEigen.pow_dvd_iff (π x : Int F) (n : ℕ) :
    π ^ n ∣ x ↔ Valued.v (x : F) ≤ Valued.v (π : F) ^ n := by sorry
