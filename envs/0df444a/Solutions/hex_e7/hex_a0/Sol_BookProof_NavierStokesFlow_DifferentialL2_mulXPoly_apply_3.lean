-- Prove2me | solution 3 for BookProof.NavierStokesFlow.DifferentialL2.mulXPoly_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:26.588862+00:00
-- url     : https://prove2.me/submissions/d94a868d-e45c-4c2d-8fe3-a6ee37eeb588

-- Generated from ChapterNavierStokesDifferentialL2.lean — theorem BookProof.NavierStokesFlow.DifferentialL2.mulXPoly_apply
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Mathlib
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LpNat BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.ThreeComponent BookProof.NavierStokesFlow.CanonicalVector
open BookProof.NavierStokesFlow.LagrangianEsa

noncomputable section
theorem solution (i : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    mulXPoly i p = X i * p := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold mulXPoly; first | rfl | simp_all | ring | omega | grind | aesop)
