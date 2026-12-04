-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.valuation_ring_unit_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:02:26.975786+00:00
-- url     : https://prove2.me/submissions/2b78c902-bbfa-4d26-8746-885a5fac8c5b

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_09.hex_00.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_unit_ball_iff_norm_le_one
import Theorems.hex_e9.hex_98.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_norm_p_Cp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions NumberField
variable (p : ℕ) [Fact p.Prime]
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution : Formalism.MainNotions.KernelEntryData.ValR p (Formalism.MainNotions.KernelEntryData.valuationRingCp p) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [mem_unit_ball_iff_norm_le_one, mem_unit_ball_iff_norm_le_one, norm_inv]
    rcases le_total ‖x‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
  · rw [mem_unit_ball_iff_norm_le_one, norm_inv, norm_p_Cp, inv_inv, not_le]
    exact_mod_cast (Fact.out : p.Prime).one_lt
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
