-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairValH_continuousOn_03a268ed72b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:50:13.366059+00:00
-- url     : https://prove2.me/submissions/08ad78d4-2c0c-42ff-b6ce-a666a81d6b4f

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_54.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_eval_map_int_rat_db48bc9ddd12
import Theorems.hex_f1.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_h_continuousOn_d24b465888e6
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) (n : ℕ) (f f' : MRing ι) :
    ContinuousOn (pairValH d.A n (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) f'))
      {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
  have he : pairValH d.A n (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) f') = fun z =>
      eval z (map (Int.castRingHom ℂ) f) * starRingEnd ℂ (eval z (map (Int.castRingHom ℂ) f')) /
        ((d.A.h z ^ (2 * n) : ℝ) : ℂ) := by
    funext z
    simp only [pairValH, eval_map_int_rat]
  rw [he]
  refine ContinuousOn.div (((MvPolynomial.continuous_eval _).mul
    (Complex.continuous_conj.comp (MvPolynomial.continuous_eval _))).continuousOn)
    (Complex.continuous_ofReal.comp_continuousOn ((h_continuousOn d).pow _)) fun z hz => ?_
  exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (d.A.pos z hz).ne')
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
