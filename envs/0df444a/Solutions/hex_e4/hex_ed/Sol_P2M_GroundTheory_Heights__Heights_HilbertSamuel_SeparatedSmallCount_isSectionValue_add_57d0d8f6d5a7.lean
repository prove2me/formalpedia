-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isSectionValue_add_57d0d8f6d5a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:07:15.955579+00:00
-- url     : https://prove2.me/submissions/1d12c767-e299-42a5-b86e-7c4996d59e65

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_40.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_add_0036a05b723f
import Theorems.hex_0b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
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
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {τ : ℕ} {s t : Ω} {z : (Σ k, ι k) → ℂ} {v w : ℂ}
    (hv : IsSectionValue y a τ s z v) (hw : IsSectionValue y a τ t z w) :
    IsSectionValue y a τ (s + t) z (v + w) := by
  obtain ⟨dg, dh, g, h, hg, hh, hd, he, hz0, rfl⟩ := hv
  obtain ⟨dg', dh', g', h', hg', hh', hd', he', hz0', rfl⟩ := hw
  have hdeg : dg' + dh = dg + dh' := funext fun k => by
    have e1 := hd k
    have e2 := hd' k
    have : ((dg' k + dh k : ℕ) : ℤ) = ((dg k + dh' k : ℕ) : ℤ) := by push_cast; linarith
    simpa only [Pi.add_apply] using (Nat.cast_inj.mp this)
  refine ⟨dg + dh', dh + dh', g * h' + g' * h, h * h',
    LocalRep.isMultiHomog_add (LocalRep.isMultiHomog_mul hg hh')
      (by rw [← hdeg]; exact LocalRep.isMultiHomog_mul hg' hh),
    LocalRep.isMultiHomog_mul hh hh', fun k => ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_add]
    linarith [hd k]
  · rw [map_add, map_mul, map_mul, map_mul, he, he']
    ring
  · rw [map_mul, map_mul]
    exact mul_ne_zero hz0 hz0'
  · simp only [map_add, map_mul]
    rw [div_add_div _ _ hz0 hz0']
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
