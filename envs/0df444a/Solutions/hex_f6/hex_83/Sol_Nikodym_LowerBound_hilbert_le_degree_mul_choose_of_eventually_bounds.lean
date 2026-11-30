-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_le_degree_mul_choose_of_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:53:03.731676+00:00
-- url     : https://prove2.me/submissions/feb95fe2-921d-4edf-b5b6-58b9d30cd4fc

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_7c.hex_8f.Thm_Nikodym_LowerBound_degree_eq_of_eventually_bounds

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hΔ : 0 < Δ)
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) (t : ℕ) :
    hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I) := by
  rw [degree_eq_of_eventually_bounds hΔ hlow (Eventually.of_forall hup)]
  exact hup t
end Nikodym.LowerBound
