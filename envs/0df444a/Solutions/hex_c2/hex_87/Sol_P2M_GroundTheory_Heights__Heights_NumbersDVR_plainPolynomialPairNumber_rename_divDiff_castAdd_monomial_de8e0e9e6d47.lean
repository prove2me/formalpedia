-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_castAdd_monomial_de8e0e9e6d47
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:14:46.903746+00:00
-- url     : https://prove2.me/submissions/54e09629-665d-46f6-96be-a958ff1f2336

import Mathlib
import Definitions.hex_60.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitMore
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Theorems.hex_e7.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_term_tail_f883aa284771
import Theorems.hex_61.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_monomial_tail_68f45462416c
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6
import Theorems.hex_f9.hex_41.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_term_tail_55c7e265dc52


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPolynomialPairNumber
open plainPairNumber (term rename_divDiff_eq_sum)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.plainPolynomialPairNumber
theorem _root_.solution {N q : ℕ} (i : Fin N) (G : MvPolynomial (Fin N) ℤ)
    (t : Fin q →₀ ℕ) (c : ℤ) :
    rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff (Fin.castAdd q i)
        (rename (Fin.castAdd q) G * rename (Fin.natAdd N) (monomial t c))) =
      rename (Sum.map (Fin.castAdd q) (Fin.castAdd q))
          (rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff i G)) *
        rename (fun j : Fin q => (Sum.inl (Fin.natAdd N j) : Fin (N + q) ⊕ Fin (N + q)))
          (monomial t c) := by
  classical
  set T : Fin (N + q) →₀ ℕ := t.mapDomain (Fin.natAdd N) with hT
  have hinj : Function.Injective
      (fun μ : Fin N →₀ ℕ => Finsupp.mapDomain (Fin.castAdd q) μ + T) :=
    fun a b h => Finsupp.mapDomain_injective (Fin.castAdd_injective _ _) (add_right_cancel h)
  have hsub : (rename (Fin.castAdd q) G * monomial T c).support ⊆
      G.support.image (fun μ => Finsupp.mapDomain (Fin.castAdd q) μ + T) := by
    intro ν hν
    rw [mem_support_iff, coeff_mul_monomial'] at hν
    split_ifs at hν with hle
    · have hmem : ν - T ∈ (rename (Fin.castAdd q) G).support :=
        mem_support_iff.mpr (left_ne_zero_of_mul hν)
      rw [support_rename_of_injective (Fin.castAdd_injective _ _), Finset.mem_image] at hmem
      obtain ⟨μ, hμ, he⟩ := hmem
      exact Finset.mem_image.mpr ⟨μ, hμ, by rw [he, tsub_add_cancel_of_le hle]⟩
    · exact absurd rfl hν
  rw [rename_monomial, ← hT, rename_divDiff_eq_sum (Fin.castAdd q i) _ hsub,
    Finset.sum_image fun a _ b _ h => hinj h, rename_divDiff_eq_sum i G subset_rfl, map_sum,
    Finset.sum_mul, rename_monomial_tail]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hc : ∀ j, (Finsupp.mapDomain (Fin.castAdd q) μ + T) (Fin.castAdd q j) = μ j := by
    intro j
    have hj : Fin.castAdd q j ∉ Set.range (Fin.natAdd N : Fin q → Fin (N + q)) := by
      rintro ⟨k, hk⟩
      have := congrArg Fin.val hk
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castAdd_injective _ _), hT,
      Finsupp.mapDomain_of_notMem_range _ _ hj, add_zero]
  have hn : ∀ j, (Finsupp.mapDomain (Fin.castAdd q) μ + T) (Fin.natAdd N j) = t j := by
    intro j
    have hj : Fin.natAdd N j ∉ Set.range (Fin.castAdd q : Fin N → Fin (N + q)) := by
      rintro ⟨k, hk⟩
      have := congrArg Fin.val hk
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hj, hT,
      Finsupp.mapDomain_apply (Fin.natAdd_injective _ _), zero_add]
  rw [coeff_mul_monomial, coeff_rename_mapDomain _ (Fin.castAdd_injective _ _),
    term_tail i μ t _ hc hn, C_mul]
  simp only [map_mul, rename_C]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR.plainPolynomialPairNumber
