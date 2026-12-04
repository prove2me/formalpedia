-- Prove2me | Theorems.hex_1f.hex_5c.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_familyRestriction_of_harishChandra
-- name    : Formalism.MainNotions.StandardLattice.HarishChandraReduction.familyRestriction_of_harishChandra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:23.476553+00:00
-- url     : https://prove2.me/theorems/1f5c1962-a40b-5dda-9b2a-62bf5d9cbe4a
-- title:
--   Harish Chandra Reduction: family Restriction of harish Chandra
-- statement:
--   The Harish Chandra Reduction construction uses the family Restriction of harish Chandra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfFormalDegreeInput.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfFormalDegreeInput.lean#L131-L134

import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.StandardLattice.HarishChandraReduction
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.StandardLattice.HarishChandraReduction.familyRestriction_of_harishChandra (hHC : ∀ x (i : Fm.Ix x), Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.HCFormalDegree (Fm.D x i))
    (hL : DiscreteSeriesWeylDimension.LowKMultOne) (hE : DiscreteSeriesWeylDimension.DiscreteSeriesExists) : FamilySigmaDegreeTwoSidedBound Fm := by sorry
