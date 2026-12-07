-- Prove2me | Theorems.hex_33.hex_70.Thm_GlobalTheory_RunJoin_PageOK_runNum
-- name    : GlobalTheory.RunJoin.PageOK.runNum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:37:39.579059+00:00
-- url     : https://prove2.me/theorems/3370cff8-839c-5d49-bc3a-c773979c32c9
-- title:
--   Page OK: run Num
-- statement:
--   The Page OK construction uses the run Num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CombinedBoundForRunScalars.lean#L13-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CombinedBoundForRunScalars.lean#L13-L47

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_0c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RootDiscriminantDegreeRatioLeRootDiscriminantSq
import Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CombinedValuationBoundAlgebraicPointsStatement
import Definitions.hex_a0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CombinedBoundForRunScalars
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory GlobalTheory.RunJoin

theorem GlobalTheory.RunJoin.PageOK.runNum {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (hj : InR D j) {large₂ : SizeData₂ D} {X : PJ D B P j}
    {H : KHyp} {C2 A2 CT : ℝ} {ka wL wF : WeightFamilies.Wt D j} {Tn nP nW : ℕ} {h0 : ℝ}
    (hP : PageOK large₂ X H C2 A2 CT ka wL wF Tn nP nW h0) :
    GlobalTheory.PtTie.RunNum D wL (cc D large₂ C2 A2 7 wL) ∧ 0 < cc D large₂ C2 A2 7 wL := by sorry
