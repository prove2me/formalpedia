-- Prove2me | solution 1 for BookProof.FockCubicUnbounded.confAt_injective
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T11:51:50.209178+00:00
-- url     : https://prove2.me/submissions/c0b499b1-a25d-4770-8b88-cb35f0f78f64

-- Generated from ChapterFockCubicUnbounded.lean — solution of BookProof.FockCubicUnbounded.confAt_injective
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Theorems.hex_49.hex_af.Thm_BookProof_FockCubicUnbounded_confAt_self
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockCubicUnbounded



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockSecondQuantization

set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) {m m' : ℕ} (h : confAt k m = confAt k m') : m = m' := by

  have := congrArg (fun β : Conf => β k) h
  simpa [confAt_self] using this
