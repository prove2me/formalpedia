-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cut_section_0b7997bbf46b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:19:19.243511+00:00
-- url     : https://prove2.me/submissions/07204ced-8704-4826-873c-39588924c374

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Theorems.hex_0e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_support_91fd1ac27180
import Theorems.hex_e5.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_mul_left_e36babbe62bc
import Theorems.hex_be.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_finset_sum_c9281cf70001
import Theorems.hex_08.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_add_of_divCycle_ne_zero_d5bb0810b8ec
import Theorems.hex_2f.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_ratDiv_90b2969a9db0
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_19.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classList_length_of_mem_support_fe70f044d187
import Theorems.hex_43.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_pairDiff_mul_92ffd0efb78e
import Theorems.hex_e8.hex_21.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_rename_vars_c54e0d859ef5
import Theorems.hex_f1.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (hC3 : CutByEffectiveDivisor.Statement.{0}) (hϖ : Irreducible ϖ)
    {P : Ideal (MRing ι O)} {e : ℕ} (hP : IsModelOver P (e + 1)) {r : ℕ} (z z' : Fin r → K → ℤ)
    (fs gs : Fin r → MRing ι O) (hD : ∀ i, IsVerticalDivisor P ϖ (z i - z' i) (fs i) (gs i))
    {cs ch : K → ℕ} {s h : MRing ι O} (hs : IsMultiHomog s cs) (hh : IsMultiHomog h ch) (hsP : s ∉ P)
    (hhP : h ∉ P)
    (hgen : ∀ H, (divCycle P s H ≠ 0 ∨ divCycle P h H ≠ 0) → (C ϖ : MRing ι O) ∉ H →
      ∀ i, IsVerticalDivisor H ϖ (z i - z' i) (fs i) (gs i))
    {m : ℕ} (hm : 1 ≤ m) {A : MvPolynomial (Fin r) ℤ} {Bs : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℤ}
    (hBs : IsPairExpansion m A Bs) (Q : List (K → ℤ)) (hQ : Q.length + m = e + 1) :
    pairNum P z z' fs gs Bs ((fun k => (cs k : ℤ) - ch k) :: Q) =
      cycEval (fun W => if (C ϖ : MRing ι O) ∈ W then classNum z A Q W - classNum z' A Q W
        else pairNum W z z' fs gs Bs Q) (ratDiv P s h) := by
  set c : K → ℤ := fun k => (cs k : ℤ) - ch k with hc
  set cl : Fin r ⊕ Fin r → K → ℤ := Sum.elim z z' with hcl
  have hsh := ratDiv_finite_support P s h
  have hlen : ∀ i, ∀ μ ∈ (Bs i).support, (classList cl μ ++ Q).length = e := by
    intro i μ hμ
    rw [List.length_append, classList_length_of_mem_support _ (hBs.homogeneous i) hμ]
    omega

  have step : ∀ i, ∀ μ ∈ (Bs i).support,
      cycEval (fun G => vNumL G (c :: (classList cl μ ++ Q))) (ratDiv P (fs i) (gs i)) =
        cycEval (fun W => if (C ϖ : MRing ι O) ∈ W then vNumL W ((z i - z' i) :: (classList cl μ ++ Q))
          else cycEval (fun G => vNumL G (classList cl μ ++ Q)) (ratDiv W (fs i) (gs i))) (ratDiv P s h) := by
    intro i μ hμ
    refine cut_list_ratDiv hC3 hϖ (hD i) hs hh hsP hhP (fun H hH hϖH => hgen H hH hϖH i) _ ?_
    rw [hlen i μ hμ]
    exact hP

  have hL : pairNum P z z' fs gs Bs (c :: Q) = ∑ i, ∑ μ ∈ (Bs i).support, (Bs i).coeff μ *
      cycEval (fun G => vNumL G (c :: (classList cl μ ++ Q))) (ratDiv P (fs i) (gs i)) := by
    unfold pairNum
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (fun W : Ideal (MRing ι O) => classNum (Sum.elim z z') (Bs i) (c :: Q) W) =
        fun W : Ideal (MRing ι O) => ∑ μ ∈ (Bs i).support, (Bs i).coeff μ * vNumL W (c :: (classList cl μ ++ Q)) := by
      funext W
      unfold classNum
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [vNumL_perm W List.perm_middle]
    rw [e1, cycEval_finset_sum _ _ _ (ratDiv_finite_support P (fs i) (gs i))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [cycEval_mul_left _ _ _ (ratDiv_finite_support P (fs i) (gs i))]
  rw [hL]
  have hR : ∑ i, ∑ μ ∈ (Bs i).support, (Bs i).coeff μ *
      cycEval (fun G => vNumL G (c :: (classList cl μ ++ Q))) (ratDiv P (fs i) (gs i)) =
      cycEval (fun W => ∑ i, ∑ μ ∈ (Bs i).support, (Bs i).coeff μ *
        (if (C ϖ : MRing ι O) ∈ W then vNumL W ((z i - z' i) :: (classList cl μ ++ Q))
          else cycEval (fun G => vNumL G (classList cl μ ++ Q)) (ratDiv W (fs i) (gs i)))) (ratDiv P s h) := by
    rw [cycEval_finset_sum _ _ _ hsh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cycEval_finset_sum _ _ _ hsh]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [cycEval_mul_left _ _ _ hsh, step i μ hμ]
  rw [hR]
  refine cycEval_congr_support fun W hW => ?_
  by_cases hϖW : (C ϖ : MRing ι O) ∈ W
  · simp only [if_pos hϖW]

    have hadd : ∀ (a₁ a₂ : K → ℤ) (l : List (K → ℤ)), e ≤ l.length →
        vNumL W ((a₁ + a₂) :: l) = vNumL W (a₁ :: l) + vNumL W (a₂ :: l) := by
      intro a₁ a₂ l hl
      by_cases h1 : divCycle P s W = 0
      · have h2 : divCycle P h W ≠ 0 := by
          intro h2
          apply hW
          simp [ratDiv, h1, h2]
        exact vNumL_add_of_divCycle_ne_zero hϖ hP hh h2 hϖW a₁ a₂ l hl
      · exact vNumL_add_of_divCycle_ne_zero hϖ hP hs h1 hϖW a₁ a₂ l hl
    have ht : e ≤ (m - 1) + Q.length := by omega
    have e2 : ∀ i, ∑ μ ∈ (Bs i).support, (Bs i).coeff μ * vNumL W ((z i - z' i) :: (classList cl μ ++ Q)) =
        classNum cl (pairDiff i * Bs i) Q W := fun i =>
      (classNum_pairDiff_mul hadd z z' i (hBs.homogeneous i) Q ht).symm
    simp only [e2]
    have e3 := map_sum (classNumAddHom cl Q W) (fun i => pairDiff i * Bs i) Finset.univ
    simp only [classNumAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e3
    rw [← e3]
    have e4 : ∑ i, pairDiff i * Bs i = rename Sum.inl A - rename Sum.inr A := by
      rw [hBs.expansion]
      rfl
    rw [e4]
    have e5 := map_sub (classNumAddHom cl Q W) (rename Sum.inl A) (rename Sum.inr A)
    simp only [classNumAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e5
    rw [e5, classNum_rename_vars, classNum_rename_vars]
    rfl
  · simp only [if_neg hϖW]
    unfold pairNum
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (fun G : Ideal (MRing ι O) => classNum (Sum.elim z z') (Bs i) Q G) =
        fun G : Ideal (MRing ι O) => ∑ μ ∈ (Bs i).support, (Bs i).coeff μ * vNumL G (classList cl μ ++ Q) := rfl
    rw [e1, cycEval_finset_sum _ _ _ (ratDiv_finite_support W (fs i) (gs i))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [cycEval_mul_left _ _ _ (ratDiv_finite_support W (fs i) (gs i))]
end GroundTheory.Heights₂.Heights.NumbersDVR
