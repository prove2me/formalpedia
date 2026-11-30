-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.G_eq_of_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:51:49.628131+00:00
-- url     : https://prove2.me/submissions/117be8ab-aa8f-494c-b7fa-328953738e80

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
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
open MeasureTheory Set Filter Topology
namespace Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
theorem _root_.solution {y : ℝ} (hy : y ≤ 1) :
    G y = -(y * (Real.log y - 1 - Real.eulerMascheroniConstant)) := by
  unfold G
  have hs : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, abelian₂ n * max (y / n - 1) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn.1
    have h2 : y / n - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by linarith)]
      linarith
    rw [max_eq_right h2, mul_zero]
  rw [hs, zero_sub]
end Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
