-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.orderOf_prPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:06:00.312685+00:00
-- url     : https://prove2.me/submissions/3620a1a8-4d31-41d9-a3ba-6277251de8eb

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
import Theorems.hex_db.hex_07.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_prPsi_eq_one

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
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution (e : Formalism.HC.Frame) (φ : e.GG) (hc : e.cc ∉ Subgroup.zpowers φ) :
    orderOf (prPsi e φ) = orderOf φ := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [← map_pow]
  constructor
  · intro h
    rcases prPsi_eq_one e _ h with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ Subgroup.npow_mem_zpowers φ n) hc
  · intro h; rw [h, map_one]
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
