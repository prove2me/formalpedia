-- Prove2me | Theorems.hex_46.hex_d0.Thm_P2M_GlobalTheory_BK_BKDat_smodEq_Y__iff_32e8c64fad52
-- name    : P2M_GlobalTheory_BK_BKDat_smodEq_Y__iff_32e8c64fad52
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:52.75475+00:00
-- url     : https://prove2.me/theorems/46d01a82-f3b6-470f-b7e5-ab8dcaf9dfcc
-- title:
--   P2 M Global Theory BK BKDat smod Eq Y  iff 32e8c64fad52: P2 M Global Theory BK BKDat smod Eq Y  iff 32e8c64fad52
-- statement:
--   The P2 M Global Theory BK BKDat smod Eq Y  iff 32e8c64fad52 construction uses the P2 M Global Theory BK BKDat smod Eq Y  iff 32e8c64fad52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L94-L107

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

theorem P2M_GlobalTheory_BK_BKDat_smodEq_Y__iff_32e8c64fad52 (x y : D.Y') (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {(l : O)} ^ n • ⊤ : Submodule O D.Y')] ↔
      ∃ z ∈ D.Y', (x : Vec K a ι) - y = ((l : K) ^ n) • z := by sorry

alias «GlobalTheory».«BK».«BKDat».«smodEq_Y'_iff» := P2M_GlobalTheory_BK_BKDat_smodEq_Y__iff_32e8c64fad52
