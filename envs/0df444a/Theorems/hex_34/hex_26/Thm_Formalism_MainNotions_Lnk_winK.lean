-- Prove2me | Theorems.hex_34.hex_26.Thm_Formalism_MainNotions_Lnk_winK
-- name    : Formalism.MainNotions.Lnk.winK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:54:55.314126+00:00
-- url     : https://prove2.me/theorems/3426cc2e-cbd5-5abf-9a70-b8a73ab50895
-- title:
--   Lnk: win K
-- statement:
--   The Lnk construction uses the win K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1561-L1626
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1561-L1626

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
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
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.Lnk.winK (P : ParameterChoice' D L) (sN : SizeN L) (sK : SizeK L) (h3 : 3 ≤ L.sc.x)
    (hE4 : L.sc.x ^ (9 : ℝ) ≤ Real.exp (1 * L.sc.x ^ L.sc.eps)) :
    6 * (D.R.f : ℝ) * (L.sc.x + 1) * (L.etaSz + 1) ≤ L.sc.b / L.sc.x := by sorry
