-- Prove2me | Theorems.hex_0c.hex_f4.Thm_GlobalTheory_ShareEig_diffOn_prod
-- name    : GlobalTheory.ShareEig.diffOn_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:33:09.522206+00:00
-- url     : https://prove2.me/theorems/0cf45684-2656-5d99-94f9-1f7a84e3f194
-- title:
--   Share Eig: diff On prod
-- statement:
--   The Share Eig construction uses the diff On prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainEigenspaceShare.lean#L154-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainEigenspaceShare.lean#L154-L161

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormPullbackIsBoundedSectionStatement
import Definitions.hex_cb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelBlockOfEq
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_42.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannExtensionOfLogGrowth
import Definitions.hex_ca.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainEigenspaceShare
import Theorems.hex_cc.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_diffOn_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareEig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {U C : Type} [Group U] [MulAction U C]

theorem GlobalTheory.ShareEig.diffOn_prod {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {s : Set V} (u : Finset ι)
    (f : ι → V → ℂ) (h : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun y => ∏ i ∈ u, f i y) s := by sorry
