-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.first_hypothesis_of_lifting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:18.073075+00:00
-- url     : https://prove2.me/submissions/e90df494-2f43-4ee4-8782-014c51e0b1b5

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_c6.hex_67.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_dvd_discr_iff_ram
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution (D : D7) (h : Formalism.MainNotions.UnusedSlot33.Conclusion1 D) : Formalism.MainNotions.ZetaZeroFreeRegion.adm1 D := by
  obtain ⟨hCM, hdeg, hram, -, -, -, hrd⟩ := h
  exact ⟨hCM, hdeg, fun p hp => (jnt_dvd_discr_iff_ram D p hp).trans (hram p hp),
    D.host.der.norm_mu, D.host.der.unramEF,
    fun p hp hd P hP hl h => D.host.der.decompConj p hp hd P h, hrd.symm⟩
end _root_.Formalism.MainNotions.ZetaZeroFreeRegion
end Formalism.MainNotions.GlobalTheoryTheory
