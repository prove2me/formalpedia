-- Prove2me | Theorems.hex_37.hex_e3.Thm_GlobalTheory_CuspUnif_mem_SS_of_decay
-- name    : GlobalTheory.CuspUnif.mem_SS_of_decay
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:46:03.206204+00:00
-- url     : https://prove2.me/theorems/37e3bff3-0e02-5558-9c28-9011107dae45
-- title:
--   Cusp Unif: mem SS of decay
-- statement:
--   The Cusp Unif construction uses the mem SS of decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/La1sqEqOfUnXEq.lean#L21-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/La1sqEqOfUnXEq.lean#L21-L58

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOfIsOrtho
import Definitions.hex_19.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FjNormMulExpLeSupFlow
import Definitions.hex_18.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EqZeroOfLePolyExp
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_La1sqEqOfUnXEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspUnif
open NumberField ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.CuspUnif.mem_SS_of_decay (X : Data E r) (hr : 0 < r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsBddSec la P)
    {C c : ℝ} (hc : 0 < c) (h : ∀ x ∈ X.dom, X.pnorm la P x ^ 2 ≤ C * Real.exp (-c / X.firstMinimumSq x)) : P ∈ X.SS la := by sorry
