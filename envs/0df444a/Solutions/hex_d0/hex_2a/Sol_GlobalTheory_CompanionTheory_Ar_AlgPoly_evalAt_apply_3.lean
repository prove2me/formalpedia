-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.AlgPoly.evalAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:29.079187+00:00
-- url     : https://prove2.me/submissions/63a31961-caef-47b1-b69a-d660fb180e33

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem solution (w : (Σ k, ι k) → ℂ) (f : MRing ι) :
    evalAt w f = eval w (map (Int.castRingHom ℂ) f) := by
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
  | (try unfold evalAt; try unfold eval; try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
