-- Prove2me | solution 1 for Formalism.MainNotions.S.residEv_of_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:40:51.635534+00:00
-- url     : https://prove2.me/submissions/cf641160-3093-4798-bc7d-641d7e2d236f

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_58.hex_70.Thm_Formalism_MainNotions_S_splitsCompl_of_ncard
import Theorems.hex_ea.hex_40.Thm_Formalism_MainNotions_S_root_discriminant_ge_two
import Theorems.hex_23.hex_ed.Thm_Formalism_MainNotions_S_level_norm_one_mod_conductor
import Theorems.hex_de.hex_bb.Thm_Formalism_MainNotions_S_discriminant_eq_base_sq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
open Ideal NumberField Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.S
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C₄ C₅ : ℝ) (h59 : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅) (h7 : ShortIntervalPrimes.FamilyRankTwoMassConclusion Fm)
    (h5 : ShortIntervalPrimes.FamilyPrimesAsPropTwoFive Fm) (h7r : ShortIntervalPrimes.FamilyPrimesAsPropTwoSeven Fm) : ResidEv Fm := by
  obtain ⟨x7, -, H7⟩ := h7.1 1 1 one_pos one_pos
  obtain ⟨C5, -, x5, -, H5⟩ := h5
  obtain ⟨Cr, -, xr, -, Hr⟩ := h7r
  refine ⟨max (Fm.x1 + 1) (max x7 (max x5 xr)), fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_left _ _) hx
    linarith
  have hb := le_trans (le_max_right _ _) hx
  have hx7 : x7 ≤ x := le_trans (le_max_left _ _) hb
  have hc := le_trans (le_max_right _ _) hb
  have hx5 : x5 ≤ x := le_trans (le_max_left _ _) hc
  have hxr : xr ≤ x := le_trans (le_max_right _ _) hc
  have p1 : UnusedSlot33.Conclusion1 (Fm.D x i) := (h59 x hx1 i).1
  have key := (H7 x hx7 i ⟨C5, H5 x hx5 i⟩).2.1
  refine ⟨root_discriminant_ge_two _ p1, fun u => ?_, ?_, ?_, discriminant_eq_base_sq _ p1⟩
  · exact splitsCompl_of_ncard _ _ ((Fm.D x i).mem u).A.T_prime
      (key _ ((Fm.D x i).mem u).A.T_prime (level_norm_one_mod_conductor _ u)).2
  · exact splitsCompl_of_ncard _ _ ((Fm.D x i).host.g_prime 0) (key _ ((Fm.D x i).host.g_prime 0) (Hr x hxr i 0).2.1).2
  · exact splitsCompl_of_ncard _ _ ((Fm.D x i).host.g_prime 1) (key _ ((Fm.D x i).host.g_prime 1) (Hr x hxr i 1).2.1).2
end Formalism.MainNotions.S
