-- Prove2me | Theorems.hex_33.hex_e4.Thm_P2M_GlobalTheory_BK_BKDat_isPrecomplete_Y__51c8d095b2be
-- name    : P2M_GlobalTheory_BK_BKDat_isPrecomplete_Y__51c8d095b2be
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:26:52.844659+00:00
-- url     : https://prove2.me/theorems/33e4bdb4-a11f-56f3-8487-29596ff3783f
-- title:
--   P2 M Global Theory BK BKDat is Precomplete Y  51c8d095b2be: P2 M Global Theory BK BKDat is Precomplete Y  51c8d095b2be
-- statement:
--   The P2 M Global Theory BK BKDat is Precomplete Y  51c8d095b2be construction uses the P2 M Global Theory BK BKDat is Precomplete Y  51c8d095b2be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L120-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L120-L197

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K]
variable [CompleteSpace K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
open GlobalTheory.BK.BKDat
variable (D : BKDat O K l e a ι η H)

theorem P2M_GlobalTheory_BK_BKDat_isPrecomplete_Y__51c8d095b2be : IsPrecomplete (Ideal.span {(l : O)}) D.Y' := by sorry

alias «GlobalTheory».«BK».«BKDat».«isPrecomplete_Y'» := P2M_GlobalTheory_BK_BKDat_isPrecomplete_Y__51c8d095b2be
