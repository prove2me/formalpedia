-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.step_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:14:29.676137+00:00
-- url     : https://prove2.me/submissions/9b1b9e80-711b-409c-a5d1-782d6d047c8c

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
import Theorems.hex_2e.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_detFac_ne
import Theorems.hex_37.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_log_norm_prod_zpow
import Theorems.hex_04.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_sum_dy
import Theorems.hex_24.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_cc_base
import Theorems.hex_33.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_cc_step
import Theorems.hex_8c.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_rFac_ne
import Theorems.hex_31.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_blk_none_of_not
import Theorems.hex_c0.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_exists_blk_of_proper
import Theorems.hex_9b.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_log_detFac
import Theorems.hex_d6.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_log_rFac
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
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
theorem _root_.solution (M : FlagModel y Ψ N j) (τ : Ψ) (a : Fin N) {ζ : NonPluckerBlocks M.blk → ℂ} (hζ : ∀ k, ζ k ≠ 0)
    {S : Matrix (Fin N) (Fin N) ℂ} (hS : IsBlockDiag j S) (hSd : S.det ≠ 0) (i : Fin N) :
    ∑ k, (M.dy (τ, i) k : ℝ) * Real.log ‖cc M τ ζ S k‖ + Real.log ‖eFac M τ a ζ S i‖ =
      (if IsProperStep N j i then 0 else
          (if (i : ℕ) + 1 = j then (if (a : ℕ) < j then Real.log ‖minorIJ S (wIdx N j) (wIdx N j)‖ else 0)
            else Real.log ‖minorIJ S (omIdx N j) (omIdx N j)‖)) -
        ((if j ≤ (i : ℕ) + 1 then Real.log ‖minorIJ S (wIdx N j) (wIdx N j)‖ else 0) +
          (if (i : ℕ) + 1 = N then Real.log ‖minorIJ S (omIdx N j) (omIdx N j)‖ else 0)) := by
  have hd := detFac_ne hS hSd i
  have hP : (∏ k', ζ k' ^ M.b (τ, i) k') ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hζ k)
  have hA := log_norm_prod_zpow (M.b (τ, i)) ζ hζ
  rw [sum_dy, ← log_detFac hS hSd i]
  simp only [cc_base]
  rw [← hA]
  unfold eFac
  by_cases hp : IsProperStep N j i
  · obtain ⟨k, hk⟩ := exists_blk_of_proper (M := M) (τ := τ) hp
    rw [if_pos hp, if_pos hp, hk]
    simp only [Option.elim]
    rw [cc_step M τ ζ S hk, norm_mul, norm_inv, Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 hd))
      (norm_ne_zero_iff.2 hP), Real.log_inv, norm_one, Real.log_one]
    ring
  · rw [if_neg hp, if_neg hp, blk_none_of_not hp, ← log_rFac a S i]
    simp only [Option.elim]
    rw [norm_mul, norm_mul, norm_inv, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hP)
      (inv_ne_zero (norm_ne_zero_iff.2 hd))) (norm_ne_zero_iff.2 (rFac_ne a hS hSd i)),
      Real.log_mul (norm_ne_zero_iff.2 hP) (inv_ne_zero (norm_ne_zero_iff.2 hd)), Real.log_inv]
    ring
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
