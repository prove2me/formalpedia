-- Prove2me | Theorems.hex_11.hex_18.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_two_mul_mem_of_ptY_eq_zero
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.two_mul_mem_of_ptY_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:32.854715+00:00
-- url     : https://prove2.me/theorems/11180ea9-2d51-5827-a353-219717732fea
-- title:
--   Is Analytic Uniformization: two mul mem of pt Y eq zero
-- statement:
--   The Is Analytic Uniformization construction uses the two mul mem of pt Y eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L349-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L349-L358

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.two_mul_mem_of_ptY_eq_zero (hg : IsAnalyticUniformization L.lattice g)
    {z : ℂ} (hz : z ∉ L.lattice) (hY : ptY (g z) = 0) : 2 * z ∈ L.lattice := by sorry
