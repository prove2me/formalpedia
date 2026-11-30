-- Prove2me | solution 1 for BookProof.SqSumOuterFamily.SqFamily.truncHam_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T21:10:42.665056+00:00
-- url     : https://prove2.me/submissions/f0ab5a88-58e6-4147-80d8-810ed1843777

-- Generated from ChapterSqSumOuterSingleTime.lean — solution of BookProof.SqSumOuterFamily.SqFamily.truncHam_eventuallyEq
import Mathlib
import Definitions.hex_83.hex_cd.Def_ChapterSqSumOuterSingleTime
import Theorems.hex_84.hex_6a.Thm_BookProof_SqSumOuterFamily_SqFamily_truncHam_eq_of_support
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
open BookProof.SqSumOuterFamily
open BookProof.SqSumOuterFamily.SqFamily




open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.HashimotoShiftInvert BookProof.SirkSingleTime
open BookProof.QgTimeIndependent BookProof.QgTruncationResolvent
open BookProof.DirectSumEsa BookProof.HermiteProductCore
open BookProof.HermiteProductCore

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (F : SqFamily) (x : outerCore F.dim) :
    ∀ᶠ N in atTop, (truncHam F N x : outerFock F.dim) = F.outerHam x := by

  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n : ℕ,
      ((x : outerFock F.dim) : ∀ n : ℕ, L2d (F.dim n)) n ≠ 0 → n ≤ N₀ := by
    obtain ⟨N₀, hN₀⟩ := x.2.1.bddAbove
    exact ⟨N₀, fun n hn => hN₀ hn⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  refine truncHam_eq_of_support F x fun n hn => ?_
  by_contra hne
  exact absurd (hN₀ n hne) (by omega)
