-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isCompact_wt_le_dd9b0e0f8bd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:17:22.968006+00:00
-- url     : https://prove2.me/submissions/10220122-6477-4a28-9dc3-8f008d3964a1

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
import Theorems.hex_aa.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_eq_sum_b3e56dabc76a
import Theorems.hex_11.hex_41.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_entry_sq_le_wt_91e4d55728b7
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
theorem _root_.solution (ε : Fin n → Bool) (R : ℝ) :
    IsCompact {h : Matrix (Fin n) (Fin n) ℂ | inUJ ε h ∧ wt h ≤ R} := by
  have hwt : Continuous (wt : Matrix (Fin n) (Fin n) ℂ → ℝ) := by
    have : (wt : Matrix (Fin n) (Fin n) ℂ → ℝ) = fun g => ∑ i, ∑ j, ‖g i j‖ ^ 2 := funext wt_eq_sum
    rw [this]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_id.matrix_elem i j).norm).pow 2
  have hcl : IsClosed {h : Matrix (Fin n) (Fin n) ℂ | inUJ ε h ∧ wt h ≤ R} := by
    refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_le hwt continuous_const)
    exact (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) (R + 1)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 _
  refine IsCompact.of_isClosed_subset hK hcl ?_
  rintro h ⟨-, hR⟩ i - j -
  have h1 := (entry_sq_le_wt h i j).trans hR
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖h i j‖ - 1), norm_nonneg (h i j)]
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
