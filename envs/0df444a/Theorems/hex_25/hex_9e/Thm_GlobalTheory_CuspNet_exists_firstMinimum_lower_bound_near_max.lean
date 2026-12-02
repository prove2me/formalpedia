-- Prove2me | Theorems.hex_25.hex_9e.Thm_GlobalTheory_CuspNet_exists_firstMinimum_lower_bound_near_max
-- name    : GlobalTheory.CuspNet.exists_firstMinimum_lower_bound_near_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:23.982053+00:00
-- url     : https://prove2.me/theorems/259e8759-a5b2-5464-a68b-abde29a588d8
-- title:
--   Cusp Net: exists first Minimum lower bound near max
-- statement:
--   The Cusp Net construction uses the exists first Minimum lower bound near max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFirstMinimumLowerBoundNearMax.lean#L54-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFirstMinimumLowerBoundNearMax.lean#L54-L103

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_21.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Topology
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.CuspNet

theorem GlobalTheory.CuspNet.exists_firstMinimum_lower_bound_near_max {r : ℕ} (hr : 0 < r) (X : DataX E r) (la : Wt X.Ψ r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ X.SS la, ∀ z ∈ X.dom,
      (∀ x ∈ X.dom, X.pnorm la P x ≤ 2 * X.pnorm la P z) → 0 < X.pnorm la P z → ε ≤ X.la1 z := by sorry
