-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_affineHilbertPoly_of_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:35:08.101147+00:00
-- url     : https://prove2.me/submissions/555895c6-0251-4e53-ab34-17d8f4ba6702

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_18.hex_23.Thm_Nikodym_LowerBound_natDegree_le_and_coeff_of_eventually_bounds

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hΔ : 0 < Δ)
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).natDegree = quotDim I := by
  obtain ⟨hle, hc⟩ := natDegree_le_and_coeff_of_eventually_bounds hlow hup
  refine natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  rw [hc]
  exact div_ne_zero (Nat.cast_ne_zero.mpr hΔ.ne')
    (Nat.cast_ne_zero.mpr (quotDim I).factorial_ne_zero)
end Nikodym.LowerBound
