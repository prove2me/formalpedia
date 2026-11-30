-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.plMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:42.853908+00:00
-- url     : https://prove2.me/submissions/6746afd5-5861-4bf8-947e-8a943acd6c00

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_8f.hex_39.Thm_Formalism_MainNotions_Lnk_gcode_injective
import Theorems.hex_60.hex_2b.Thm_Formalism_MainNotions_Lnk_mcode_plMap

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
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (D : D7) (e : Formalism.HC.Frame) (he : D.R.toFrame = e) : Function.Injective (plMap D e) := by
  intro τ τ' h
  have h1 : gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG) = gcode _ ((D.eTau τ' : D.R.Psi) : D.R.GG) := by
    rw [← mcode_plMap D e he τ, h, mcode_plMap D e he τ']
  exact D.eTau.injective (Subtype.ext (gcode_injective _ h1))
end Formalism.MainNotions.Lnk
