-- Prove2me | Theorems.hex_39.hex_59.Thm_GlobalTheory_UU_SuppRel_supp_rel
-- name    : GlobalTheory.UU.SuppRel.supp_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:17.724171+00:00
-- url     : https://prove2.me/theorems/39597a95-fb35-537d-8388-160da98165df
-- title:
--   Supp Rel: supp rel
-- statement:
--   The Supp Rel construction uses the supp rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ThetaSupportPairIffDegreeTwoSumDiff.lean#L64-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ThetaSupportPairIffDegreeTwoSumDiff.lean#L64-L109

import Mathlib
import Definitions.hex_14.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_FinrankComplexReal
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_ef.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TensorComponentNeZeroIff
import Definitions.hex_e7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LineBundleSectionsTorusTorsionWeightSpacesStatement
import Definitions.hex_f5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionTensorAbelianPartNeZeroIffStatement
import Definitions.hex_f2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFormulaAlgClosureWithExpansionsStatement
import Definitions.hex_a8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionTensorFullLeftSupportStatement
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLinearFourierJacobiExpansionFamilyStatement
import Definitions.hex_00.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOneDimStatement
import Definitions.hex_11.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullbackSectionFamilyNeZeroIffStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_9b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaSupportPairIffDegreeTwoSumDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.SuppRel

theorem GlobalTheory.UU.SuppRel.supp_rel : Laws → Laws2 → (AllPre fun {V} _ _ _ {D} {A} {G} _ _ U => ∀ θ f, U.Theta θ f → ∀ a b : D.X, ((∃ j, (f a).f j ≠ 0) ∧ ∃ j, (f b).f j ≠ 0) ↔ (U.Supp (Kbar V) 2 (a + b) ∧ U.Supp (Kbar V) 2 (a - b))) := by sorry
