-- Prove2me | solution 2 for BookProof.FockOneParticleGap.confEnergy_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:31:16.771737+00:00
-- url     : https://prove2.me/submissions/d07f504b-e271-4e4a-9a54-0f5c63513bc9

-- Generated from ChapterFockOneParticleGap.lean — theorem BookProof.FockOneParticleGap.confEnergy_zero
import Mathlib
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
open BookProof.FockOneParticleGap












noncomputable section


open BookProof.FockSecondQuantization BookProof.FarisLavine BookProof.NavierStokesFlow
open Filter Topology
theorem solution (e : ℕ → ℝ) : confEnergy e (0 : Conf) = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
