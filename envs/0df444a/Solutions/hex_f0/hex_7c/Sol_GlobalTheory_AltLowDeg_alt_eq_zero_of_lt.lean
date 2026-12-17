-- Prove2me | solution 1 for GlobalTheory.AltLowDeg.alt_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:36:59.411393+00:00
-- url     : https://prove2.me/submissions/8101e703-5705-42e5-802b-89a5e90b0907

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegree
import Theorems.hex_2c.hex_a6.Thm_GlobalTheory_AltLowDeg_sum_fin_le_sum_of_injective
import Theorems.hex_82.hex_cd.Thm_GlobalTheory_AltLowDeg_alt_monomial_eq_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_a6.hex_29.Thm_GlobalTheory_FormalLog_degree_eq_sum
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.AltLowDeg
namespace GlobalTheory.AltLowDeg
theorem _root_.solution (n : ℕ) (ψ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hψ : ∀ (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ),
      ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P)
    (P : MvPolynomial (Fin n) ℝ) (d : ℕ) (hP : P.IsHomogeneous d) (hd : d < ∑ i : Fin n, (i : ℕ)) :
    ψ P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun α hα => ?_
  by_cases h : ∃ i j, i ≠ j ∧ α i = α j
  · obtain ⟨i, j, hij, he⟩ := h
    exact alt_monomial_eq_zero ψ hψ α _ hij he
  · exfalso
    push_neg at h
    have hinj : Function.Injective (α : Fin n → ℕ) := fun i j e => by
      by_contra hne; exact h i j hne e
    have hw := hP (mem_support_iff.1 hα)
    have hdeg : ∑ i, α i = d := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact hw
    have := sum_fin_le_sum_of_injective hinj
    omega
end GlobalTheory.AltLowDeg
