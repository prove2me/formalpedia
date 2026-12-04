-- Prove2me | Theorems.hex_13.hex_40.Thm_P2M_GlobalTheory_LevGeo_gam_keeps_L__72490379bb95
-- name    : P2M_GlobalTheory_LevGeo_gam_keeps_L__72490379bb95
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:35.704512+00:00
-- url     : https://prove2.me/theorems/1340170a-588a-55a9-a474-5082e83b3329
-- title:
--   P2 M Global Theory Lev Geo gam keeps L  72490379bb95: P2 M Global Theory Lev Geo gam keeps L  72490379bb95
-- statement:
--   The P2 M Global Theory Lev Geo gam keeps L  72490379bb95 construction uses the P2 M Global Theory Lev Geo gam keeps L  72490379bb95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualDataTransvectionPrincipalLevel.lean#L15-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualDataTransvectionPrincipalLevel.lean#L15-L50

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIntegralLevelMulKappa
import Definitions.hex_09.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelArithmeticGroupsContainCongruenceStatement
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_38.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualDataTransvectionPrincipalLevel
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.LevGeo

theorem P2M_GlobalTheory_LevGeo_gam_keeps_L__72490379bb95 {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : DataX E r)
    (A : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (hA : A ≠ 0)
    (hΛ : X.Λ = Submodule.span (𝓞 E) {v | ∃ a ∈ A, ∃ u ∈ X.L', v = a • u}) :
    ∀ γ ∈ X.Γ, ∀ v ∈ X.L', (γ : Matrix (Fin r) (Fin r) E).mulVec v ∈ X.L' := by sorry

alias «GlobalTheory».«LevGeo».«gam_keeps_L'» := P2M_GlobalTheory_LevGeo_gam_keeps_L__72490379bb95
