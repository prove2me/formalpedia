-- Prove2me | Theorems.hex_23.hex_b2.Thm_BookProof_NavierStokesFlow_FockOfFock_dGamma_inner_eq_integral
-- name    : BookProof.NavierStokesFlow.FockOfFock.dGamma_inner_eq_integral
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T07:10:59.660425+00:00
-- url     : https://prove2.me/theorems/23b2c217-42d3-4e16-8dbc-fd15e0fc64dc
-- title:
--   `BookProof.NavierStokesFlow.FockOfFock.dGamma_inner_eq_integral` (μ : Measure Ω) (w : Ω → ℝ) (dens : M → Ω → ℝ) (hint : ∀ m, Integrable (fun ξ => w ξ * dens m ξ) μ) (v : FockDom M)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockEsa`.
--
--   `BookProof.NavierStokesFlow.FockOfFock.dGamma_inner_eq_integral` (μ : Measure Ω) (w : Ω → ℝ) (dens : M → Ω → ℝ) (hint : ∀ m, Integrable (fun ξ => w ξ * dens m ξ) μ) (v : FockDom M) : (inner ℂ ((v : FockL2 M)) ((dGamma (symbolOfIntegral μ w dens) v : FockDom M) : FockL2 M) : ℂ).re = ∫ ξ, w ξ * (inner ℂ ((v : FockL2 M)) ((numberDensityOp dens ξ v : FockDom M) : FockL2 M) : ℂ).re ∂μ
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockOfFock.dGamma_inner_eq_integral`.

-- Generated from ChapterNavierStokesFockEsa.lean — theorem BookProof.NavierStokesFlow.FockOfFock.dGamma_inner_eq_integral
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.NavierStokesFlow


open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]
variable {M : Type*} [DecidableEq M] {Ω : Type*} [MeasurableSpace Ω]

theorem BookProof.NavierStokesFlow.FockOfFock.dGamma_inner_eq_integral (μ : Measure Ω) (w : Ω → ℝ) (dens : M → Ω → ℝ)
    (hint : ∀ m, Integrable (fun ξ => w ξ * dens m ξ) μ) (v : FockDom M) :
    (inner ℂ ((v : FockL2 M)) ((dGamma (symbolOfIntegral μ w dens) v : FockDom M) : FockL2 M)
        : ℂ).re
      = ∫ ξ, w ξ * (inner ℂ ((v : FockL2 M))
          ((numberDensityOp dens ξ v : FockDom M) : FockL2 M) : ℂ).re ∂μ := by sorry
