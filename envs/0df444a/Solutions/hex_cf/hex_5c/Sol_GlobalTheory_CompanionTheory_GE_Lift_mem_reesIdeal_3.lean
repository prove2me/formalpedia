-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GE.Lift.mem_reesIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:14:08.791071+00:00
-- url     : https://prove2.me/submissions/63949cdb-a2fa-4384-b63c-6c5f2d55c033

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Lift
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
variable {I N}
theorem solution {L : ℕ → Ideal (MvPolynomial (Fin (N + 1)) R)}
    {hL : ∀ k e, (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k * L e ≤ L (e + k)}
    {p : MvPolynomial (Fin (N + 1)) (reesAlgebra I)} :
    p ∈ reesIdeal L hL ↔ ∀ d, phi I N d p ∈ L d := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold reesIdeal; try unfold phi; first | tauto | simp_all | grind | aesop)
