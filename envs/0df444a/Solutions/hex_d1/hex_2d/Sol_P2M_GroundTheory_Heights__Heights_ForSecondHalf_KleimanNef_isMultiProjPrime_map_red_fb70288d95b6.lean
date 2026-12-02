-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_isMultiProjPrime_map_red_fb70288d95b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:11.63567+00:00
-- url     : https://prove2.me/submissions/7d6cdffa-f134-4cfd-8122-4e2dd2d045bb

import Mathlib
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_01.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GeoNum
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
import Definitions.hex_6a.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNef
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a5.hex_60.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomogIdeal_map_e1ed5f7bf88c
import Theorems.hex_7f.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_isMultiHomogIdeal_map_b96ed60ef60f
import Theorems.hex_ce.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ker_red_le_f1caf9eaab4b
import Theorems.hex_2a.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_mem_map_red_iff_04a0d6ebab83
import Theorems.hex_8e.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_red_surjective_6a59d6b0919c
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.KleimanNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.KleimanNef
theorem _root_.solution (p : ℕ) {V : Ideal (MRing ι)} (hV : IsMultiProjPrime V)
    (hp : ((p : ℕ) : MRing ι) ∈ V) : IsMultiProjPrime (V.map (red p)) := by
  have : V.IsPrime := hV.1
  refine ⟨Ideal.map_isPrime_of_surjective (red_surjective p) (ker_red_le p hp),
    isMultiHomogIdeal_map _ hV.2.1, fun k => ?_⟩
  obtain ⟨i, hi⟩ := hV.2.2 k
  refine ⟨i, fun h => hi ?_⟩
  have h' : red p (X ⟨k, i⟩ : MRing ι) ∈ V.map (red p) := by
    simpa only [red, map_X] using h
  exact (mem_map_red_iff p hp _).1 h'
end GroundTheory.Heights₂.Heights.ForSecondHalf.KleimanNef
