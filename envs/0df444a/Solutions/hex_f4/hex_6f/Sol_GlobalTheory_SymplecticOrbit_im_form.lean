-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.im_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:00.41169+00:00
-- url     : https://prove2.me/submissions/acc05763-ec9e-4d8d-a938-8bc2b9770fb0

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
namespace GlobalTheory.SymplecticOrbit
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (v : Fin g → ℂ) :
    (star v ⬝ᵥ (τ *ᵥ v)).im =
      (fun i => (v i).re) ⬝ᵥ (τ.map Complex.im *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (τ.map Complex.im *ᵥ fun i => (v i).im) := by
  have h : ∑ i, ∑ j, (v i).re * (τ i j).re * (v j).im =
      ∑ i, ∑ j, (v i).im * (τ i j).re * (v j).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hτ.apply i j]; ring
  have e : (star v ⬝ᵥ (τ *ᵥ v)).im = ∑ i, ∑ j, ((v i).re * (τ i j).re * (v j).im -
      (v i).im * (τ i j).re * (v j).re + (v i).re * ((τ i j).im * (v j).re) +
      (v i).im * ((τ i j).im * (v j).im)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  rw [e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h, dotProduct, mulVec,
    Finset.mul_sum, map_apply]
  ring
end GlobalTheory.SymplecticOrbit
