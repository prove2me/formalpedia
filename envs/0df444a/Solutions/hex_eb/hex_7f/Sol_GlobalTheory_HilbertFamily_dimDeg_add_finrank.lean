-- Prove2me | solution 1 for GlobalTheory.HilbertFamily.dimDeg_add_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:42:28.320176+00:00
-- url     : https://prove2.me/submissions/ce8459b3-f1f4-4329-89d0-7cca0a242672

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres
import Theorems.hex_fb.hex_97.Thm_GlobalTheory_HilbertFamily_exists_retract
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.HilbertFamily
open MvPolynomial
namespace GlobalTheory.HilbertFamily
theorem _root_.solution {A σ : Type} [CommRing A] [Finite σ] (I : Ideal (MvPolynomial σ A))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ)
    (K : Type) [Field K] [Algebra A K] :
    Module.finrank K (K ⊗[A] piece I e) + ZM.dimDeg (I.map (map (algebraMap A K))) e =
      Nat.card {d : σ →₀ ℕ | d.degree = e} := by
  obtain ⟨r, hr⟩ := exists_retract I hI e
  have hinj : Function.Injective ((piece I e).subtype.baseChange K) := by
    apply Function.LeftInverse.injective (g := r.baseChange K)
    intro z
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id,
      LinearMap.id_apply]
  let ε := algebraTensorAlgEquiv (σ := σ) A K
  let ψ : MvPolynomial σ K →ₗ[K] K ⊗[A] (MvPolynomial σ A ⧸ I) :=
    (Ideal.Quotient.mkₐ A I).toLinearMap.baseChange K ∘ₗ ε.symm.toLinearMap
  have hψ : ∀ F : MvPolynomial σ A, ψ (map (algebraMap A K) F) = 1 ⊗ₜ Ideal.Quotient.mk I F := by
    intro F
    have : ε.symm (map (algebraMap A K) F) = 1 ⊗ₜ F := by
      rw [AlgEquiv.symm_apply_eq, algebraTensorAlgEquiv_tmul, one_smul]
    change (Ideal.Quotient.mkₐ A I).toLinearMap.baseChange K (ε.symm _) = _
    rw [this]
    rfl
  have hker : ∀ G, ψ G = 0 ↔ G ∈ I.map (map (algebraMap A K)) := by
    intro G
    have h1 := Algebra.TensorProduct.lTensor_ker (A := K) (Ideal.Quotient.mkₐ A I)
      (Ideal.Quotient.mkₐ_surjective A I)
    have h2 : RingHom.ker (Ideal.Quotient.mkₐ A I) = I := Ideal.Quotient.mkₐ_ker A I
    rw [h2] at h1
    have h3 : (map (algebraMap A K) : MvPolynomial σ A →+* MvPolynomial σ K) =
        (ε.toRingEquiv : _ →+* _).comp
          (Algebra.TensorProduct.includeRight (R := A) (A := K)
            (B := MvPolynomial σ A)).toRingHom := by
      refine RingHom.ext fun F => ?_
      change _ = ε (1 ⊗ₜ F)
      rw [algebraTensorAlgEquiv_tmul, one_smul]
    have h4 : I.map (Algebra.TensorProduct.includeRight (R := A) (A := K)
        (B := MvPolynomial σ A)).toRingHom = _ := h1.symm
    rw [h3, ← Ideal.map_map, h4, Ideal.map_comap_of_equiv, Ideal.mem_comap, RingHom.mem_ker]
    rfl
  have hrange : (homogeneousSubmodule σ K e).map ψ = (piece I e).baseChange K := by
    apply le_antisymm
    · rintro _ ⟨G, hG, rfl⟩
      rw [G.as_sum, map_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hd' : d.degree = e := by
        rw [Finsupp.degree_eq_weight_one]
        exact hG (mem_support_iff.1 hd)
      have : (monomial d (coeff d G) : MvPolynomial σ K) =
          coeff d G • map (algebraMap A K) (monomial d 1) := by
        simp [smul_monomial]
      rw [this, map_smul, hψ]
      exact Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem _
        ⟨_, isHomogeneous_monomial 1 hd', rfl⟩)
    · rintro _ ⟨z, rfl⟩
      induction z with
      | zero => simp
      | add z w hz hw => rw [map_add]; exact add_mem hz hw
      | tmul c n =>
        obtain ⟨_, F, hF, rfl⟩ := n
        refine ⟨c • map (algebraMap A K) F,
          Submodule.smul_mem _ _ (IsHomogeneous.map hF _), ?_⟩
        rw [map_smul, hψ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
  haveI : Module.Finite K (homogeneousSubmodule σ K e) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ K e)
  have h := LinearMap.finrank_range_add_finrank_ker (ψ ∘ₗ (homogeneousSubmodule σ K e).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, hrange, Submodule.baseChange,
    LinearMap.finrank_range_of_inj hinj, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  have hk : LinearMap.ker ψ = (I.map (map (algebraMap A K))).restrictScalars K :=
    Submodule.ext hker
  rw [hk] at h
  refine h.trans ?_
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
end GlobalTheory.HilbertFamily
