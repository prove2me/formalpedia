-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NonEll.locFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:30.740563+00:00
-- url     : https://prove2.me/submissions/6ccc2362-0921-4940-a81d-ed7080ba7981

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Theorems.hex_69.hex_5c.Thm_GlobalTheory_CompanionTheory_NonEll_formB_add_right
import Theorems.hex_8d.hex_6e.Thm_GlobalTheory_CompanionTheory_NonEll_formB_zero_right
import Theorems.hex_7d.hex_ad.Thm_GlobalTheory_CompanionTheory_NonEll_eq_zero_of_left
import Theorems.hex_25.hex_f8.Thm_GlobalTheory_CompanionTheory_NonEll_eigen_pair
import Theorems.hex_89.hex_ac.Thm_GlobalTheory_CompanionTheory_NonEll_eigen_le
import Theorems.hex_d0.hex_df.Thm_GlobalTheory_CompanionTheory_NonEll_iSup_eigen
import Theorems.hex_99.hex_47.Thm_GlobalTheory_CompanionTheory_NonEll_perpD_eigSum
import Theorems.hex_d2.hex_f0.Thm_GlobalTheory_CompanionTheory_NonEll_conj_mul_ne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.NonEll
theorem _root_.solution (D : GL (Fin n) ℂ) (hs : (nrmC D).val.charpoly.Separable) {z : ℂ}
    (hz : (nrmC D).val.charpoly.IsRoot z) (hz1 : ‖z‖ ≠ 1) :
    ∃ W₁ W₂ : Submodule ℂ (Fin n → ℂ), W₁ ≠ ⊥ ∧ W₁ ≤ W₂ ∧ perpD (starRingEnd ℂ) D W₁ = W₂ ∧
      perpD (starRingEnd ℂ) D W₂ = W₁ := by
  have n1 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 1 < a → 1 ≤ b → a * b ≠ 1 := fun {a b} _ _ ha hb => by nlinarith
  have n2 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a < 1 → b ≤ 1 → a * b ≠ 1 := fun {a b} h0 h1 ha hb => by nlinarith
  have p1 : perpD (starRingEnd ℂ) D (eigSum D (fun μ => 1 < ‖μ‖)) = eigSum D (fun μ => 1 ≤ ‖μ‖) :=
    perpD_eigSum D hs (R := fun μ => ‖μ‖ < 1) (P' := fun μ => ‖μ‖ ≤ 1)
      (fun μ ν hμ hν => conj_mul_ne (n1 (norm_nonneg _) (norm_nonneg _) hμ hν))
      (fun μ => le_or_gt 1 ‖μ‖) (fun μ => (lt_or_ge 1 ‖μ‖))
      (fun μ ν hμ hν => conj_mul_ne (by
        rw [mul_comm]; exact n2 (norm_nonneg _) (norm_nonneg _) hν hμ))
  have p2 : perpD (starRingEnd ℂ) D (eigSum D (fun μ => 1 ≤ ‖μ‖)) = eigSum D (fun μ => 1 < ‖μ‖) :=
    perpD_eigSum D hs (R := fun μ => ‖μ‖ ≤ 1) (P' := fun μ => ‖μ‖ < 1)
      (fun μ ν hμ hν => conj_mul_ne (by
        rw [mul_comm]; exact n1 (norm_nonneg _) (norm_nonneg _) hν hμ))
      (fun μ => lt_or_ge 1 ‖μ‖) (fun μ => le_or_gt 1 ‖μ‖)
      (fun μ ν hμ hν => conj_mul_ne (n2 (norm_nonneg _) (norm_nonneg _) hμ hν))
  refine ⟨_, _, ?_, ?_, p1, p2⟩
  · intro hbot
    have hev : (endN D).HasEigenvalue z := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact hz
    obtain ⟨e, hee⟩ := hev.exists_hasEigenvector
    have he := hee.1
    have he0 := hee.2
    rcases lt_or_gt_of_ne hz1 with hlt | hgt
    · refine he0 (eq_zero_of_left D e fun y => ?_)
      have hy : y ∈ ⨆ μ, (endN D).eigenspace μ := by rw [iSup_eigen D hs]; trivial
      induction hy using Submodule.iSup_induction' with
      | mem ν y hy =>
        by_cases hν : 1 < ‖ν‖
        · have : y ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := hbot ▸ eigen_le D hν hy
          rw [(Submodule.mem_bot ℂ).1 this]
          exact formB_zero_right D e
        · exact eigen_pair D he hy (conj_mul_ne (n2 (norm_nonneg _) (norm_nonneg _) hlt (not_lt.1 hν)))
      | zero => exact formB_zero_right D e
      | add a b _ _ ha hb => rw [formB_add_right, ha, hb, add_zero]
    · have : e ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := hbot ▸ eigen_le D hgt he
      exact he0 ((Submodule.mem_bot ℂ).1 this)
  · exact iSup_le fun μ => eigen_le D (le_of_lt μ.2)
end GlobalTheory.CompanionTheory.NonEll
