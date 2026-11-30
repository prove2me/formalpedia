-- Prove2me | Theorems.hex_3a.hex_18.Thm_GlobalTheory_ValZeroSection_valV_lt_of_nval_lt
-- name    : GlobalTheory.ValZeroSection.valV_lt_of_nval_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:18:43.147134+00:00
-- url     : https://prove2.me/theorems/3a18f1bc-b6a2-5f4e-bc8a-803e82af579f
-- title:
--   Val Zero Section: val V lt of nval lt
-- statement:
--   The Val Zero Section construction uses the val V lt of nval lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CurveSectionStatement.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CurveSectionStatement.lean#L85-L94

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped WithZero
open GlobalTheory GlobalTheory.ValZeroSection

theorem GlobalTheory.ValZeroSection.valV_lt_of_nval_lt {T : CDVR} {x y : T.Fr} (hx : x ≠ 0) (h : nval T.V 1 x < nval T.V 1 y) :
    valV T.V y < valV T.V x := by sorry
