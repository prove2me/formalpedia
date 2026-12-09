-- Prove2me | solution 1 for GlobalTheory.CuspDescent.exists_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:01:19.143916+00:00
-- url     : https://prove2.me/submissions/41139e85-0b5d-4578-98a2-8fba182ec81e

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_22.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_lam_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.CuspDescent
theorem _root_.solution (hr : 0 < r) {x : Frame X.Ψ r} {ε : ℝ} (h : X.firstMinimumSq x < ε) :
    ∃ v : X.Λ, v ≠ 0 ∧ sqLen X x v < ε := by
  obtain ⟨u, hu, hu0⟩ := AR.Inst.lam_ne X hr
  obtain ⟨t, ⟨v, hv, hv0, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (by exact ⟨_, ⟨u, hu, hu0, rfl⟩⟩) h
  exact ⟨⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h), ht⟩
end GlobalTheory.CuspDescent
