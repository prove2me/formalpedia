-- Prove2me | Theorems.hex_27.hex_fe.Thm_BookProof_NavierStokesFlow_FockOfFock_dGamma_basis
-- name    : BookProof.NavierStokesFlow.FockOfFock.dGamma_basis
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T06:42:07.354569+00:00
-- url     : https://prove2.me/theorems/27fe4923-9866-4a5e-a360-c5947d6baa54
-- title:
--   `BookProof.NavierStokesFlow.FockOfFock.dGamma_basis` (ω : M → ℝ) (n : Conf M) : dGamma ω (fockBasis n) = ((confEnergy ω n : ℝ) : ℂ) • fockBasis n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockEsa`.
--
--   `BookProof.NavierStokesFlow.FockOfFock.dGamma_basis` (ω : M → ℝ) (n : Conf M) : dGamma ω (fockBasis n) = ((confEnergy ω n : ℝ) : ℂ) • fockBasis n
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockOfFock.dGamma_basis`.

-- Generated from ChapterNavierStokesFockEsa.lean — theorem BookProof.NavierStokesFlow.FockOfFock.dGamma_basis
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.NavierStokesFlow


open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]

theorem BookProof.NavierStokesFlow.FockOfFock.dGamma_basis (ω : M → ℝ) (n : Conf M) :
    dGamma ω (fockBasis n) = ((confEnergy ω n : ℝ) : ℂ) • fockBasis n := by sorry
