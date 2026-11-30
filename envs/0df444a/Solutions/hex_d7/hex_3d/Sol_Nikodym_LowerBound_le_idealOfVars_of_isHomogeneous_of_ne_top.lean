-- Prove2me | solution 1 for Nikodym.LowerBound.le_idealOfVars_of_isHomogeneous_of_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:05:39.843188+00:00
-- url     : https://prove2.me/submissions/8e9422a1-8316-4a77-93d5-a12e403a9b40

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) : J ≤ idealOfVars (Fin n) K := by
  intro f hf
  have h0 : homogeneousComponent 0 f ∈ J := homogeneousComponent_mem_of_mem hJh hf 0
  rw [homogeneousComponent_zero] at h0
  have hc : coeff 0 f = 0 := by
    by_contra hne
    exact hJ (J.eq_top_of_isUnit_mem h0 ((isUnit_iff_ne_zero.mpr hne).map C))
  rw [← pow_one (idealOfVars (Fin n) K), mem_pow_idealOfVars_iff']
  intro x hx
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
  subst hx
  exact hc
end Nikodym.LowerBound
