-- Prove2me | Theorems.hex_04.hex_d3.Thm_BookProof_QgCouplingDGammaSum_dGamma_diagCol_apply
-- name    : BookProof.QgCouplingDGammaSum.dGamma_diagCol_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:18:35.689968+00:00
-- url     : https://prove2.me/theorems/04d3b8f1-ade5-4767-83fe-c5d23e2510d3
-- title:
--   `BookProof.QgCouplingDGammaSum.dGamma_diagCol_apply` (lam : ℕ → ℝ) (u : FockAlg) (α : Conf) : dGamma (diagCol lam) u α = ((occEnergy lam α : ℝ) : ℂ) * u α
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.dGamma_diagCol_apply` (lam : ℕ → ℝ) (u : FockAlg) (α : Conf) : dGamma (diagCol lam) u α = ((occEnergy lam α : ℝ) : ℂ) * u α
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.dGamma_diagCol_apply`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.dGamma_diagCol_apply
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.dGamma_diagCol_apply (lam : ℕ → ℝ) (u : FockAlg) (α : Conf) :
    dGamma (diagCol lam) u α = ((occEnergy lam α : ℝ) : ℂ) * u α := by sorry
