-- Prove2me | Theorems.hex_05.hex_e5.Thm_GlobalTheory_LengthTie_sum_sImg_succ
-- name    : GlobalTheory.LengthTie.sum_sImg_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:13:31.40403+00:00
-- url     : https://prove2.me/theorems/05e5edc5-78ba-5089-95c6-fd968399d9af
-- title:
--   Length Tie: sum s Img succ
-- statement:
--   The Length Tie construction uses the sum s Img succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LengthsAtPrimesLeFunctionFieldDataOfCurve.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LengthsAtPrimesLeFunctionFieldDataOfCurve.lean#L55-L57

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_ab.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAD
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_c6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OpIsDVR
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_PlacesRestrictInjective
import Definitions.hex_e3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RangeMulStep
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealisationValuesEqValuedPointOrdersStatement
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthQuotientLeOfOrderBound
import Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ValuationEqOrdAndEqZero
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_f9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRingHomTensorOmSOfPoint
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSectionMaps
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthsAtPrimesLeFunctionFieldDataOfCurve
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.T0 (TVar SVar OmS KTp KTf sImg sHom)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LengthTie
variable {Ω : Type} [Field Ω] {D N : ℕ} (j₀ : Fin (N + 1)) (x : Fin N → Ω)

theorem GlobalTheory.LengthTie.sum_sImg_succ (y : Fin (N + 1) → Ω) (hy : ∀ k, y (j₀.succAbove k) = x k * y j₀) (i : Fin D) :
    ∑ k, sImg (D := D) j₀ x (i.succ, k) * algebraMap Ω (OmS Ω D N) (y k) = 0 := by sorry
