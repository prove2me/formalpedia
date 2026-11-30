-- Prove2me | solution 1 for PositivityTheory.KReal.supp_wt_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:13:13.752343+00:00
-- url     : https://prove2.me/submissions/2bda73ef-9c35-4559-89d3-0fabd0ac12f8

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_93.hex_a9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSupp
import Theorems.hex_0d.hex_8d.Thm_PI_FockOneDegW_Core_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
section Gen
variable {σ κ : Type} [Fintype κ]
private theorem coeff_pderiv_real_seminorm_filtration (l : σ) (P : MvPolynomial σ ℂ) (γ : σ →₀ ℕ) :
    coeff γ (pderiv l P) = coeff (γ + Finsupp.single l 1) P * ((γ l : ℂ) + 1) := by
  classical
  refine MvPolynomial.induction_on' P (fun s a => ?_) (fun p q hp hq => ?_)
  · rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases hs : s = γ + Finsupp.single l 1
    · subst hs
      simp
    · rw [if_neg hs, zero_mul]
      rcases Nat.eq_zero_or_pos (s l) with h0 | hpos
      · simp [h0]
      · rw [if_neg]
        intro h
        apply hs
        rw [← h]
        exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)).symm
  · simp [hp, hq, add_mul]
end Gen
section Col
variable {p q r s : ℕ} {ν : Ix r s → ℚ} {g : Pol p q r s}
end Col
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {σ κ : Type} [Fintype κ]
namespace PositivityTheory.KReal
theorem _root_.solution (w : σ → ℕ) (l l' : σ) (P : MvPolynomial σ ℂ) (γ : σ →₀ ℕ)
    (h : coeff γ (X l * pderiv l' P) ≠ 0) :
    ∃ β ∈ P.support, Finsupp.weight w β + w l = Finsupp.weight w γ + w l' := by
  classical
  rw [coeff_X_mul'] at h
  split_ifs at h with hl
  · rw [coeff_pderiv_real_seminorm_filtration] at h
    refine ⟨γ - Finsupp.single l 1 + Finsupp.single l' 1, ?_, ?_⟩
    · rw [mem_support_iff]
      intro h0
      apply h
      rw [h0, zero_mul]
    · have hle : Finsupp.single l 1 ≤ γ := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
      have hsw : ∀ y, Finsupp.weight w (Finsupp.single y 1) = w y := by
        intro y
        simp [Finsupp.weight_apply]
      have key := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le hle)
      rw [map_add, hsw] at key
      rw [map_add, hsw]
      omega
  · exact absurd rfl h
end PositivityTheory.KReal
