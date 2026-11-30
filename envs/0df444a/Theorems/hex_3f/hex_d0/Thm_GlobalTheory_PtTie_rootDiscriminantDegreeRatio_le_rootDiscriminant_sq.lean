-- Prove2me | Theorems.hex_3f.hex_d0.Thm_GlobalTheory_PtTie_rootDiscriminantDegreeRatio_le_rootDiscriminant_sq
-- name    : GlobalTheory.PtTie.rootDiscriminantDegreeRatio_le_rootDiscriminant_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:25:18.534631+00:00
-- url     : https://prove2.me/theorems/3fd05bf5-b046-5c7b-87d5-14cb3f72d4f6
-- title:
--   Pt Tie: root Discriminant Degree Ratio le root Discriminant sq
-- statement:
--   The Pt Tie construction uses the root Discriminant Degree Ratio le root Discriminant sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RootDiscriminantDegreeRatioLeRootDiscriminantSq.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RootDiscriminantDegreeRatioLeRootDiscriminantSq.lean#L49-L59

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7b.hex_0c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algDefStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_97.hex_a3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GramSpace
import Definitions.hex_75.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_QBound
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
import Definitions.hex_0c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RootDiscriminantDegreeRatioLeRootDiscriminantSq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.PtTie

theorem GlobalTheory.PtTie.rootDiscriminantDegreeRatio_le_rootDiscriminant_sq (D : D7) : rr0 D ≤ D.host.rdE ^ (2 : ℝ) := by sorry
