-- Prove2me | solution 1 for SquareStatements.Sing.c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:30.526595+00:00
-- url     : https://prove2.me/submissions/c5992ac9-5144-40ce-9f6a-80c9591734be

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_a0.hex_64.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
import Theorems.hex_ad.hex_49.Thm_SquareStatements_Sing_mem_regRing_of_regAt
import Theorems.hex_b5.hex_26.Thm_SquareStatements_Sing_valAt_one_multihomogeneous_squares
import Theorems.hex_d0.hex_01.Thm_SquareStatements_Sing_valAt_zero_multihomogeneous_squares
import Theorems.hex_11.hex_34.Thm_P2M_SquareStatements_Sing_valAt_sum_mul__2818131a60a8
import Theorems.hex_c2.hex_5e.Thm_SquareStatements_Sing_block_diag_minor_ne_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_8c.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minor_stepCols_eq_zero
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open SquareStatements SquareStatements.Sing
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
  GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace SquareStatements.Sing
theorem _root_.solution : C5 := by
  intro K _ ι _ Φ _ y Ψ N j M wb F h p k hw hF hG hb hd hk
  classical
  obtain ⟨I0, hI0, hne⟩ := block_diag_minor_ne_zero M.j_le p.2 h hb hd
  set J := stepCols N j p.2 with hJ
  by_contra hall
  push_neg at hall
  have hreg : ∀ (q : (k : K) × ι k) (I : Finset (Fin N)),
      F.u q I ∈ regRing M.x wb ∧ F.u' I q ∈ regRing M.x wb :=
    fun q I => ⟨mem_regRing_of_regAt hw (hG.2.1 q I).1, mem_regRing_of_regAt hw (hG.2.1 q I).2⟩
  have key : ∀ I : Finset (Fin N), IsStepRows N j p.2 I →
      ∑ m : ι k, valAt M.x (F.u' I0 ⟨k, m⟩) wb * valAt M.x (F.u ⟨k, m⟩ I) wb =
        if I0 = I then 1 else 0 := by
    intro I hI
    rw [← valAt_sum_mul' hw Finset.univ (fun m => F.u' I0 ⟨k, m⟩) (fun m => F.u ⟨k, m⟩ I)
      (fun m => (hreg _ _).2) (fun m => (hreg _ _).1)]
    rw [hF.2.2.1 p k hk I0 I hI0 hI]
    split_ifs
    · exact valAt_one_multihomogeneous_squares hw
    · exact valAt_zero_multihomogeneous_squares hw
  have hterm : ∀ I : Finset (Fin N),
      ∑ m : ι k, valAt M.x (F.u' I0 ⟨k, m⟩) wb * (valAt M.x (F.u ⟨k, m⟩ I) wb * minorIJ h I J) =
        if I0 = I then minorIJ h I J else 0 := by
    intro I
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    by_cases hI : IsStepRows N j p.2 I
    · rw [key I hI]
      split_ifs <;> simp
    · rw [MinorCalc.minor_stepCols_eq_zero M.j_le h I hb hI]
      split_ifs with e
      · subst e
        exact absurd hI0 hI
      · simp
  have hsum : ∑ m : ι k, valAt M.x (F.u' I0 ⟨k, m⟩) wb *
      ∑ I : Finset (Fin N), valAt M.x (F.u ⟨k, m⟩ I) wb * minorIJ h I J = minorIJ h I0 J := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hterm]
    simp
  apply hne
  rw [← hsum]
  simp [hall]
end SquareStatements.Sing
