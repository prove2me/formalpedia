-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_rename_divDiff_natAdd_monomial_c4ca9fbc660d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:14:42.793727+00:00
-- url     : https://prove2.me/submissions/21fc9333-d7ee-4e1d-b9b2-cb5f3a07ce52

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_64.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_term_head_4be1722608ec
import Theorems.hex_8e.hex_22.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_rename_monomial_head_3a176c56d755
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
theorem _root_.solution {N r : ℕ} (l : Fin r) (α : Fin N →₀ ℕ) (c : ℤ)
    (Q : MvPolynomial (Fin r) ℤ) :
    rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff (Fin.natAdd N l)
        (rename (Fin.castAdd r) (monomial α c) * rename (Fin.natAdd N) Q)) =
      rename (fun i : Fin N => (Sum.inr (Fin.castAdd r i) : Fin (N + r) ⊕ Fin (N + r))) (monomial α c) *
        rename (Sum.map (Fin.natAdd N) (Fin.natAdd N))
          (rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff l Q)) := by
  classical
  set A : Fin (N + r) →₀ ℕ := α.mapDomain (Fin.castAdd r) with hA
  have hinj : Function.Injective
      (fun μ : Fin r →₀ ℕ => A + Finsupp.mapDomain (Fin.natAdd N) μ) :=
    fun a b h => Finsupp.mapDomain_injective (Fin.natAdd_injective _ _) (add_left_cancel h)
  have hsub : (monomial A c * rename (Fin.natAdd N) Q).support ⊆
      Q.support.image (fun μ => A + Finsupp.mapDomain (Fin.natAdd N) μ) := by
    intro ν hν
    rw [mem_support_iff, coeff_monomial_mul'] at hν
    split_ifs at hν with hle
    · have hmem : ν - A ∈ (rename (Fin.natAdd N) Q).support :=
        mem_support_iff.mpr (right_ne_zero_of_mul hν)
      rw [support_rename_of_injective (Fin.natAdd_injective _ _), Finset.mem_image] at hmem
      obtain ⟨μ, hμ, he⟩ := hmem
      exact Finset.mem_image.mpr ⟨μ, hμ, by rw [he, add_tsub_cancel_of_le hle]⟩
    · exact absurd rfl hν
  rw [rename_monomial, ← hA, rename_divDiff_eq_sum (Fin.natAdd N l) _ hsub,
    Finset.sum_image fun a _ b _ h => hinj h, rename_divDiff_eq_sum l Q subset_rfl, map_sum,
    Finset.mul_sum, rename_monomial_head]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hc : ∀ j, (A + Finsupp.mapDomain (Fin.natAdd N) μ) (Fin.castAdd r j) = α j := by
    intro j
    have hj : Fin.castAdd r j ∉ Set.range (Fin.natAdd N : Fin r → Fin (N + r)) := by
      rintro ⟨k, hk⟩
      have := congrArg Fin.val hk
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Finsupp.add_apply, hA, Finsupp.mapDomain_apply (Fin.castAdd_injective _ _),
      Finsupp.mapDomain_of_notMem_range _ _ hj, add_zero]
  have hn : ∀ j, (A + Finsupp.mapDomain (Fin.natAdd N) μ) (Fin.natAdd N j) = μ j := by
    intro j
    have hj : Fin.natAdd N j ∉ Set.range (Fin.castAdd r : Fin N → Fin (N + r)) := by
      rintro ⟨k, hk⟩
      have := congrArg Fin.val hk
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Finsupp.add_apply, hA, Finsupp.mapDomain_of_notMem_range _ _ hj,
      Finsupp.mapDomain_apply (Fin.natAdd_injective _ _), zero_add]
  rw [coeff_monomial_mul', if_pos le_self_add, add_tsub_cancel_left,
    coeff_rename_mapDomain _ (Fin.natAdd_injective _ _), term_head l α μ _ hc hn, C_mul]
  simp only [map_mul, rename_C]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
