-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.fderiv_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:03:56.17044+00:00
-- url     : https://prove2.me/submissions/14e3635b-885e-49ed-b9c0-41376e74be79

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution (F : (Fin g → ℂ) → ℂ) (x w : Fin g → ℂ) :
    fderiv ℂ (fun z => starRingEnd ℂ (F (star z))) x w = starRingEnd ℂ (fderiv ℂ F (star x) (star w)) := by
  by_cases h : DifferentiableAt ℂ F (star x)
  · have h1 := hasFDerivWithinAt_conj (s := Set.univ) h.hasFDerivAt.hasFDerivWithinAt
    rw [Set.preimage_univ, hasFDerivWithinAt_univ] at h1
    rw [h1.fderiv]
    rfl
  · have h' : ¬ DifferentiableAt ℂ (fun z => starRingEnd ℂ (F (star z))) x := fun hd => h (by
      have h1 := hasFDerivWithinAt_conj (F := fun z => starRingEnd ℂ (F (star z))) (x := star x)
        (s := Set.univ) (by rw [star_star]; exact hd.hasFDerivAt.hasFDerivWithinAt)
      rw [Set.preimage_univ, hasFDerivWithinAt_univ] at h1
      simpa using h1.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
    simp
end GlobalTheory.CompanionTheory.Ar.HodgeConj
