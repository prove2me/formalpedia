-- Prove2me | solution 1 for GlobalTheory.FlagPoly.eq_delPol_mul_invForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:12:13.185897+00:00
-- url     : https://prove2.me/submissions/1cdb8b41-cb82-42f2-b8f7-40db64470188

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_71.hex_dc.Thm_GlobalTheory_FlagPoly_WallDiv_root_dvd
import Theorems.hex_b6.hex_dd.Thm_GlobalTheory_FlagPoly_WallDiv_delPol_dvd
import Theorems.hex_09.hex_b4.Thm_GlobalTheory_FlagPoly_WallDiv_exists_linear
import Theorems.hex_6d.hex_68.Thm_GlobalTheory_FlagPoly_WallDiv_coef_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory.FlagPoly.WallDiv
namespace GlobalTheory.FlagPoly
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (P : Pol ι N), P.IsHomogeneous (dimFl ι N + 1) → AntiL j P → (∀ (τ : ι) (a b : Fin N), (a : ℕ) < j → j ≤ (b : ℕ) → ∃ U : Set (ι → Fin N → ℝ), IsOpen U ∧ (∃ x ∈ U, x τ a = x τ b) ∧ ∀ x ∈ U, x τ a = x τ b → ev x P = 0) → ∃ al be : ι → ℝ, P = delPol ι N * invForm j al be := by
  intro ι _ _ N j P hP hA hU
  obtain ⟨c, rfl⟩ := exists_linear hP (delPol_dvd (root_dvd hA hU))
  refine ⟨fun τ => if h : 0 < N then c (τ, ⟨0, h⟩) else 0,
    fun τ => if h : 0 < N then c (τ, ⟨N - 1, by omega⟩) else 0, ?_⟩
  congr 1
  rw [Fintype.sum_prod_type, invForm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [pLow, pHigh, Finset.mul_sum, Finset.sum_filter, pow_one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hN : 0 < N := by omega
  simp only [dif_pos hN, smul_eq_C_mul]
  by_cases hij : (i : ℕ) < j
  · rw [if_pos hij, if_neg (by omega), mul_zero, add_zero,
      coef_block hA τ ⟨0, hN⟩ i i (by simp) (by omega)]
  · rw [if_neg hij, if_pos (by omega), mul_zero, zero_add,
      coef_block hA τ i (N - 1 - i) ⟨N - 1, by omega⟩ (by simp; omega) (by omega)]
end GlobalTheory.FlagPoly
