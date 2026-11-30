-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.isPosCol_add
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:36:10.607574+00:00
-- url     : https://prove2.me/submissions/cedbc2d7-4078-408e-8b3a-8c670c9f1fb1

-- Generated from ChapterQgCouplingDGammaSum.lean — solution of BookProof.QgCouplingDGammaSum.isPosCol_add
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.QgCouplingDGammaSum




open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution {a b : ℕ → (ℕ →₀ ℂ)} (ha : IsPosCol a) (hb : IsPosCol b) :
    IsPosCol (fun k => a k + b k) := by

  intro S c
  have hsplit : (∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (c j) * ((a k + b k) j) * c k)
      = (∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (c j) * (a k) j * c k)
        + ∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (c j) * (b k) j * c k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.add_apply]
    ring
  rw [hsplit, Complex.add_re]
  exact add_nonneg (ha S c) (hb S c)
