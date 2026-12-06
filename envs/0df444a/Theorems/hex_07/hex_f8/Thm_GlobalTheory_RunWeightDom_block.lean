-- Prove2me | Theorems.hex_07.hex_f8.Thm_GlobalTheory_RunWeightDom_block
-- name    : GlobalTheory.RunWeightDom.block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:31.802733+00:00
-- url     : https://prove2.me/theorems/07f84658-4ad4-593f-a28a-7ea54d5ee12c
-- title:
--   Run Weight Dom: block
-- statement:
--   The Run Weight Dom construction uses the block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RunWeightDom.lean#L43-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RunWeightDom.lean#L43-L88

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaWeightData
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Theorems.hex_e0.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RgD_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open GlobalTheory GlobalTheory.RunWeightDom

theorem GlobalTheory.RunWeightDom.block {p : ℕ} (hp : 0 < p) (ka wL wF : Fin p → ℕ) (T Dm r c : ℤ) (hD : 0 ≤ Dm) (hr : 0 ≤ r)
    (h40 : 40 * (Dm + 2) ≤ T) (hc : c ≤ T)
    (hg : ∀ i : Fin p, i.1 + 1 < p → (T + Dm + 2) * (T + Dm + 2 + 2 * r) ≤ gapZ ka i + 2)
    (hl : ∀ i : Fin p, i.1 + 1 = p → 2 * T ^ 2 ≤ ka i)
    (hL : ∀ i : Fin p, gapZ wL i = if i.1 + 1 < p then Int.fdiv (gapZ ka i + 2) (T + Dm + 2)
      else Int.fdiv ((ka i : ℤ) - c) (T + Dm + 2))
    (hF : ∀ i, (wF i : ℤ) = ka i - T * wL i) :
    (∀ i, i + 1 < p → (ext0 wL (i + 1) : ℤ) < ext0 wL i) ∧
    (∀ i, i + 1 < p → (ext0 wF (i + 1) : ℤ) - 2 + (Dm + 2) * (ext0 wL i - ext0 wL (i + 1)) ≤ ext0 wF i) ∧
    19 * T ≤ 10 * (ext0 wL (p - 1) : ℤ) ∧ (Dm + 2) * (ext0 wL (p - 1) : ℤ) + c ≤ ext0 wF (p - 1) := by sorry
