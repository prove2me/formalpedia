-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.latF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:32:01.751388+00:00
-- url     : https://prove2.me/submissions/cbf99a30-160c-4dee-bec1-a48184eba6e8

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_3a.hex_d4.Thm_Formalism_MainNotions_Lnk_lat_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) {Cabs CH : ℝ} (h : LinkDIV Fm Cabs CH) (hNF : NuFullF Fm) (hR : J.MuRank Fm)
    (hRR : RRRankF Fm) : LatF Fm := by
  obtain ⟨C, a0, h⟩ := h
  obtain ⟨a1, hR⟩ := hR
  obtain ⟨a2, hRR⟩ := hRR
  obtain ⟨a3, hNF⟩ := hNF
  refine ⟨max a0 (max a1 (max a2 a3)), fun x hx i => ?_⟩
  have b0 : x ≥ a0 := (le_max_left _ _).trans hx
  have c1 := (le_max_right _ _).trans hx
  have b1 : x ≥ a1 := (le_max_left _ _).trans c1
  have c2 := (le_max_right _ _).trans c1
  have b2 : x ≥ a2 := (le_max_left _ _).trans c2
  have b3 : x ≥ a3 := (le_max_right _ _).trans c2
  exact lat_at _ (h x b0 i).2.2.2.2.1 (hNF x b3 i) (hR x b1 i) (hRR x b2 i)
end Formalism.MainNotions.Lnk
