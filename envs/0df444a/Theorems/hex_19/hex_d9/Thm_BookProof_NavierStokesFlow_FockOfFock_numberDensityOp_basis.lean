-- Prove2me | Theorems.hex_19.hex_d9.Thm_BookProof_NavierStokesFlow_FockOfFock_numberDensityOp_basis
-- name    : BookProof.NavierStokesFlow.FockOfFock.numberDensityOp_basis
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T07:09:51.782573+00:00
-- url     : https://prove2.me/theorems/19d98bb5-3e37-42a7-b759-ca4474680c02
-- title:
--   `BookProof.NavierStokesFlow.FockOfFock.numberDensityOp_basis` (dens : M → Ω → ℝ) (ξ : Ω) (n : Conf M) : numberDensityOp dens ξ (fockBasis n) = ((confDensity dens n ξ : ℝ) : ℂ) • fo
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockEsa`.
--
--   `BookProof.NavierStokesFlow.FockOfFock.numberDensityOp_basis` (dens : M → Ω → ℝ) (ξ : Ω) (n : Conf M) : numberDensityOp dens ξ (fockBasis n) = ((confDensity dens n ξ : ℝ) : ℂ) • fockBasis n
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockOfFock.numberDensityOp_basis`.

-- Generated from ChapterNavierStokesFockEsa.lean — theorem BookProof.NavierStokesFlow.FockOfFock.numberDensityOp_basis
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.NavierStokesFlow


open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]
variable {M : Type*} [DecidableEq M] {Ω : Type*} [MeasurableSpace Ω]

theorem BookProof.NavierStokesFlow.FockOfFock.numberDensityOp_basis (dens : M → Ω → ℝ) (ξ : Ω) (n : Conf M) :
    numberDensityOp dens ξ (fockBasis n) = ((confDensity dens n ξ : ℝ) : ℂ) • fockBasis n := by sorry
