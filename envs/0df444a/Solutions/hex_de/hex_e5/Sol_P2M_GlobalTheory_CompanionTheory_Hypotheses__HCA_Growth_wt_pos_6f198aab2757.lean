-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_pos_6f198aab2757
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:06:56.273644+00:00
-- url     : https://prove2.me/submissions/5c70cdec-035a-4fee-acc8-f6fb8eb5b0ec

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_a3.hex_32.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_eq_hs_sq_05829b3ff7fc
import Theorems.hex_03.hex_2b.Thm_Formalism_HermitianLatticeCounting_P_hs_sq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_9e.Thm_P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_hs_sq_0bd4fc15945c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
theorem _root_.solution {ε : Fin n → Bool} (hn : 0 < n) (g : UJ ε) : 0 < wt (uMat g) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : uMat g ≠ 0 := Units.ne_zero (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  obtain ⟨i, j, hij⟩ : ∃ i j, uMat g i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (Matrix.ext h)
  rw [wt_eq_hs_sq, UnitaryRecombination.hs_sq]
  have h1 : 0 < ‖uMat g i j‖ ^ 2 := by positivity
  have h2 := Finset.single_le_sum (f := fun b => ‖uMat g i b‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)
  have h3 := Finset.single_le_sum (f := fun a => ∑ b, ‖uMat g a b‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans_le (h2.trans h3)
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
