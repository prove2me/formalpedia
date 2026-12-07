-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LTPer.LogGal.tevHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:41.838509+00:00
-- url     : https://prove2.me/submissions/cdf4eb4e-a786-40e6-81bc-6428a034358f

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {R A : Type} [CommRing R] [CommRing A]
theorem solution (g : R →+* A) (y : A) (D : ℕ) (hy : y ^ D = 0) (ψ : PowerSeries R) :
    tevHom g y D hy ψ = tev g y D ψ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
