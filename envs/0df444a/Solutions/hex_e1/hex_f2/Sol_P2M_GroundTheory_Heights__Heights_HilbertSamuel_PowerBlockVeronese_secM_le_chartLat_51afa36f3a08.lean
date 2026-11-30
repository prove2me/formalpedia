-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_le_chartLat_51afa36f3a08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:30:15.048665+00:00
-- url     : https://prove2.me/submissions/a07bfcc6-2c2b-4ad5-8f06-a02167cd892b

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
import Theorems.hex_56.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {m N : ℕ} {v : Fin N → Ω}
    (hv : ∀ t, v t ∈ chartLat y a m) (n : ℕ) :
    secM (addBlock y v) (blockDeg (none : Option K) n) ≤ chartLat y a (m * n) := by
  intro s hs
  rw [secM, Submodule.mem_toAddSubgroup] at hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [aeval_def, eval₂_eq']
    refine sum_mem fun α hα => ?_
    rw [← Algebra.smul_def]
    refine zsmul_mem ?_ _
    have hprod := prod_pow_mem_chartLat (y := y) (a := a) Finset.univ (addBlock y v) α m ?_
    · have htot : ∑ p, α p = n := by
        rw [Fintype.sum_sigma, Fintype.sum_option]
        simp only [hg α hα, blockDeg]
        simp
      rwa [htot] at hprod
    · rintro ⟨k, i⟩ - hk
      cases k with
      | none => exact hv i
      | some k =>
        exfalso
        apply hk
        have h0 := hg α hα (some k)
        simp only [blockDeg, reduceCtorEq, if_false] at h0
        exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  | zero => exact zero_mem _
  | add x x' _ _ hx hx' => exact add_mem hx hx'
  | smul r x _ hx => exact zsmul_mem hx r
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
