-- Prove2me | Theorems.hex_1d.hex_bc.Thm_GlobalTheory_ColRows_LastSideProof_block_sum
-- name    : GlobalTheory.ColRows.LastSideProof.block_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:48.08931+00:00
-- url     : https://prove2.me/theorems/1dbcec8c-655a-5b9e-8d1d-9e026914ce72
-- title:
--   Last Side Proof: block sum
-- statement:
--   The Last Side Proof construction uses the block sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L124-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L124-L161

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.ColRows GlobalTheory.ColRows.LastSideProof
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (hW : W.Ok) (u : Word) (τ : X.Tau)
include hW

theorem GlobalTheory.ColRows.LastSideProof.block_sum (B : ℕ) (hB : B < R.m) :
    ∑ ρ ∈ Finset.range (R.t + 1),
        ((ext (W.sgTrue τ) (R.k - 1 + (B * (R.t + 1) + ρ)) - ext (W.lamTrue u R.m τ) (R.k - 1 + (B * (R.t + 1) + ρ) + 1) : ℤ) : ℚ) =
      (RowPar.of (W.hc u τ)).eAt B - (RowPar.of (W.hc u τ)).bAt B - ((R.t : ℚ) + 1) / 2 := by sorry
