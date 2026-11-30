-- Prove2me | solution 1 for BookProof.NavierStokesFlow.LagrangianCanonical.lagT_hasZeroDeficiencyOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T09:56:37.758709+00:00
-- url     : https://prove2.me/submissions/934bbab3-9dc4-4f8f-8238-7cd1776ada2e

-- Generated from ChapterNavierStokesLagrangianCanonical.lean — solution of BookProof.NavierStokesFlow.LagrangianCanonical.lagT_hasZeroDeficiencyOn
import Mathlib
import Definitions.hex_ed.hex_0b.Def_ChapterNavierStokesLagrangianCanonical
import Theorems.hex_60.hex_5f.Thm_BookProof_NavierStokesFlow_LagrangianCanonical_lagT_coreState
import Theorems.hex_8a.hex_32.Thm_BookProof_NavierStokesFlow_LagrangianCanonical_coreState_total
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Theorems.hex_20.hex_ed.Thm_BookProof_NavierStokesFlow_hasZeroDeficiencyOn_of_total_eigenvectors
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianCanonical

















open scoped ENNReal



open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato  BookProof.NavierStokesFlow.LagrangianKatoRellich
open BookProof.NavierStokesFlow.CanonicalVector BookProof.NavierStokesFlow.ThreeComponent














variable (nu : ℝ)

set_option maxHeartbeats 1000000 in
theorem solution : HasZeroDeficiencyOn (lpFiniteModes Vel) (lagT nu) :=
  hasZeroDeficiencyOn_of_total_eigenvectors _ _ coreState (lagLam nu)
      (lagT_coreState nu) coreState_total
