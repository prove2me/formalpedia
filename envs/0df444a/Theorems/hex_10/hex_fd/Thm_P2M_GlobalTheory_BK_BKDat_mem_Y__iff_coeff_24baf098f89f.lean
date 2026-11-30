-- Prove2me | Theorems.hex_10.hex_fd.Thm_P2M_GlobalTheory_BK_BKDat_mem_Y__iff_coeff_24baf098f89f
-- name    : P2M_GlobalTheory_BK_BKDat_mem_Y__iff_coeff_24baf098f89f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:43.586481+00:00
-- url     : https://prove2.me/theorems/10fdbcf6-7e4d-54f0-bb34-befa104225e2
-- title:
--   P2 M Global Theory BK BKDat mem Y  iff coeff 24baf098f89f: P2 M Global Theory BK BKDat mem Y  iff coeff 24baf098f89f
-- statement:
--   The P2 M Global Theory BK BKDat mem Y  iff coeff 24baf098f89f construction uses the P2 M Global Theory BK BKDat mem Y  iff coeff 24baf098f89f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L68-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L68-L92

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

theorem P2M_GlobalTheory_BK_BKDat_mem_Y__iff_coeff_24baf098f89f {v : Vec K a ι} : v ∈ D.Y' ↔ E K l e ^ η • v ∈ D.M ∧
    (∀ g, D.desc.act g v = v) ∧ ∀ τ i k, k < e → coeff k (v τ i) = 0 := by sorry

alias «GlobalTheory».«BK».«BKDat».«mem_Y'_iff_coeff» := P2M_GlobalTheory_BK_BKDat_mem_Y__iff_coeff_24baf098f89f
