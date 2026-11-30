-- Prove2me | solution 1 for Nikodym.LowerBound.exists_homogeneous_fraction_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:02:19.518793+00:00
-- url     : https://prove2.me/submissions/509b63ce-4eea-405f-9fae-6612c8e428b9

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_40.hex_58.Thm_Nikodym_LowerBound_exists_basis_fractionRing_of_span_eq_top
import Theorems.hex_a4.hex_85.Thm_Nikodym_LowerBound_isHomogeneousElem_mk
import Theorems.hex_f0.hex_11.Thm_Nikodym_LowerBound_span_image_mk_eq_top_of_pow_idealOfVars_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 200000
namespace Nikodym.LowerBound
theorem _root_.solution [J.IsPrime]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {N : ℕ}
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) :
    ∃ (Δ : ℕ) (r : Fin Δ → MvPolynomial (Fin n) K ⧸ J) (e : Fin Δ → ℕ),
      (∀ i, IsHomogeneousElem J (r i) (e i)) ∧
      LinearIndependent (MvPolynomial (Fin s) K) r ∧
      ∃ b : Module.Basis (Fin Δ) (FractionRing (MvPolynomial (Fin s) K))
          (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
        ∀ i, b i = algebraMap (MvPolynomial (Fin n) K ⧸ J) _ (r i) := by
  obtain ⟨gens, hgens, hspan⟩ := span_image_mk_eq_top_of_pow_idealOfVars_le hJh hy hN halg
  choose u hu using hgens
  set v : gens → MvPolynomial (Fin n) K ⧸ J := fun g ↦ Ideal.Quotient.mk J g.1 with hv
  have hspan' : Submodule.span (MvPolynomial (Fin s) K) (Set.range v) = ⊤ := by
    rw [← hspan, Set.image_eq_range]
    rfl
  obtain ⟨Δ, a, hli, b, hb⟩ := exists_basis_fractionRing_of_span_eq_top hspan'
  exact ⟨Δ, v ∘ a, fun i ↦ u (a i).1 (a i).2, fun i ↦ isHomogeneousElem_mk J (hu _ _).2, hli,
    b, hb⟩
end Nikodym.LowerBound
