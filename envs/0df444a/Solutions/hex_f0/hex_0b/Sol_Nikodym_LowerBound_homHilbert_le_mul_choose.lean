-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_le_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:01:13.517612+00:00
-- url     : https://prove2.me/submissions/ec9c37ed-250f-4504-99c4-65d3efcc53c8

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_d3.hex_58.Thm_Nikodym_LowerBound_card_normalizationGens_le
import Theorems.hex_a7.hex_ec.Thm_Nikodym_LowerBound_mk_mem_span_normalizationGens
import Theorems.hex_4f.hex_6d.Thm_Nikodym_LowerBound_exists_linear_normalization


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] {J : Ideal (MvPolynomial (Fin N) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin N) K)) {m : ℕ} (hm : quotDim J ≤ m + 1) :
    ∃ C : ℕ, ∀ t, homHilbert J t ≤ C * (t + m).choose m := by
  obtain ⟨y, hy, -, r, hr⟩ := exists_linear_normalization J hJ hJh
  refine ⟨(r + N).choose N, fun t ↦ ?_⟩
  have hspan : (homogeneousSubmodule (Fin N) K t).map (Ideal.Quotient.mkₐ K J).toLinearMap ≤
      Submodule.span K (normalizationGens J y r t : Set (MvPolynomial (Fin N) K ⧸ J)) := by
    rw [Submodule.map_le_iff_le_comap]
    intro F hF
    exact mk_mem_span_normalizationGens hJ hJh hy hr t hF
  haveI : Module.Finite K
      (Submodule.span K (normalizationGens J y r t : Set (MvPolynomial (Fin N) K ⧸ J))) :=
    Module.Finite.span_of_finite K (Finset.finite_toSet _)
  calc homHilbert J t
      ≤ finrank K (Submodule.span K (normalizationGens J y r t :
          Set (MvPolynomial (Fin N) K ⧸ J))) := Submodule.finrank_mono hspan
    _ ≤ (normalizationGens J y r t).card := finrank_span_finset_le_card _
    _ ≤ (r + N).choose N * (t + m).choose m := card_normalizationGens_le hm
end Nikodym.LowerBound
