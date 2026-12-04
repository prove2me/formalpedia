-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.setting_nonempty_even_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:22:09.812944+00:00
-- url     : https://prove2.me/submissions/5325e1e6-1462-4bd9-852b-d22c6ecf34f8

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
import Theorems.hex_49.hex_45.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_IsPart_zero
import Theorems.hex_c8.hex_22.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_valuation_ring_unit_ball
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution (h5 : 5 ≤ p) (Sh : Formalism.MainNotions.KernelEntryData.Shape) (he : ∀ v, Even (Sh.n' v)) (h2 : ∀ v, 2 ≤ Sh.n' v) :
    ∃ vp : ℂ_[p], Formalism.MainNotions.KernelEntryData.HidaSetting p (Formalism.MainNotions.KernelEntryData.valuationRingCp p) Sh Sh.r0 (fun _ _ _ => 0) vp := by
  have hpos : 0 < p ^ 2 - 1 := by
    have : 5 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h5 2
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hpos
  refine ⟨algebraMap (PadicAlgCl p) ℂ_[p] z, Fact.out, h5, valuation_ring_unit_ball p, ?_, he, h2, fun v => IsPart_zero _ _, le_rfl⟩
  rw [← map_pow, hz, map_natCast]
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
