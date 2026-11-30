-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.comparison_friedrichs
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:36:11.739208+00:00
-- url     : https://prove2.me/submissions/476b5aa1-fbe3-47d2-b461-c85e43acb66d

-- Generated from ChapterQgCouplingDGammaSum.lean — solution of BookProof.QgCouplingDGammaSum.comparison_friedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Theorems.hex_87.hex_98.Thm_BookProof_QgCouplingDGammaSum_isHermCol_finsetSum
import Theorems.hex_a7.hex_b3.Thm_BookProof_QgCouplingDGammaSum_isPosCol_finsetSum
import Theorems.hex_03.hex_95.Thm_BookProof_QgCouplingDGammaSum_isHermCol_numberCol
import Theorems.hex_a8.hex_ca.Thm_BookProof_QgCouplingDGammaSum_isPosCol_numberCol
import Theorems.hex_50.hex_fe.Thm_BookProof_QgCouplingDGammaSum_isHermCol_add
import Theorems.hex_ff.hex_ce.Thm_BookProof_QgCouplingDGammaSum_isPosCol_add
import Theorems.hex_48.hex_08.Thm_BookProof_FockSecondQuantization_dGamma_friedrichs_extension
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.QgCouplingDGammaSum




open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)}
    (hherm : ∀ i ∈ s, IsHermCol (cols i)) (hpos : ∀ i ∈ s, IsPosCol (cols i)) :
    ∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
      IsPositiveSelfAdjointExtension (dGammaOp (comparisonCol s cols)) A :=
  dGamma_friedrichs_extension
      (isHermCol_add (isHermCol_finsetSum hherm) isHermCol_numberCol)
      (isPosCol_add (isPosCol_finsetSum hpos) isPosCol_numberCol)
