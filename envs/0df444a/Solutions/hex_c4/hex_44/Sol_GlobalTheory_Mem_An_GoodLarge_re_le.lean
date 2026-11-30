-- Prove2me | solution 1 for GlobalTheory.Mem.An.GoodLarge.re_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:43:26.247948+00:00
-- url     : https://prove2.me/submissions/d5342539-55b9-4d2c-910d-448c83299bab

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormulaStatement
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiSqrtLogBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.GoodLarge
namespace GlobalTheory.Mem.An.GoodLarge
theorem _root_.solution (hZ : Formalism.ZeroFreeDirichlet.ZFRDirichlet) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (Q : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 0 < Q → χ ≠ 1 → GlobalTheoryTheory.GoodFor Q χ →
      ∀ s : ℝ, 1 ≤ s → Real.log q ≤ s → ∀ ρ ∈ zerosIn χ 0 (Real.exp s), ρ.re ≤ 1 - c / s := by
  obtain ⟨c, hc, H⟩ := hZ
  refine ⟨min (c / 4) (1 / 400), by positivity, (min_le_right _ _).trans (by norm_num), ?_⟩
  intro Q q _ χ hQ hχ hg s hs hqs ρ ⟨h0, h1, hT, hL⟩
  rw [sub_zero] at hT
  have hs0 : 0 < s := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  by_cases hR : Formalism.ZeroFreeDirichlet.InRegion c q ρ
  · have him := (H q χ ρ hR ⟨Or.inl hχ, hL⟩).2.2.1
    have h2 : ρ.re ≤ 1 - 1 / 400 := by
      by_contra hn
      exact hg.2.2.2 ρ (not_le.1 hn) (by rw [him, abs_zero]; exact hQ.le) hL
    have h3 : min (c / 4) (1 / 400) / s ≤ 1 / 400 :=
      (div_le_self (by positivity) hs).trans (min_le_right _ _)
    linarith
  · unfold Formalism.ZeroFreeDirichlet.InRegion at hR
    have ha : 0 ≤ |ρ.im| := abs_nonneg _
    have hLpos : 0 < Real.log (q * (|ρ.im| + 2)) := Real.log_pos (by nlinarith)
    have hL4 : Real.log (q * (|ρ.im| + 2)) ≤ 4 * s := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log (|ρ.im| + 2) ≤ s + 2 := by
        rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
        have e1 : 1 ≤ Real.exp s := Real.one_le_exp hs0.le
        have e2 : 3 ≤ Real.exp 2 := by
          have := Real.add_one_le_exp 2
          linarith
        nlinarith
      linarith
    have h2 : c / (4 * s) ≤ c / Real.log (q * (|ρ.im| + 2)) :=
      div_le_div_of_nonneg_left hc.le hLpos hL4
    have h3 : min (c / 4) (1 / 400) / s ≤ c / (4 * s) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hs0.le
    linarith [not_le.1 hR]
end GlobalTheory.Mem.An.GoodLarge
