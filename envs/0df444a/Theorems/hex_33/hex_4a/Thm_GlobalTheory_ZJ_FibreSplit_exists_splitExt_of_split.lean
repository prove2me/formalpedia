-- Prove2me | Theorems.hex_33.hex_4a.Thm_GlobalTheory_ZJ_FibreSplit_exists_splitExt_of_split
-- name    : GlobalTheory.ZJ.FibreSplit.exists_splitExt_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:38.526878+00:00
-- url     : https://prove2.me/theorems/334ac38f-bb67-5d6a-9e0d-6762a83b2558
-- title:
--   Fibre Split: exists split Ext of split
-- statement:
--   The Fibre Split construction uses the exists split Ext of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SplitAllAndIsSemiAbelian.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SplitAllAndIsSemiAbelian.lean#L37-L44

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitChartsTorusExtensionOverFieldStatement
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedProjectiveChartsSplitGenericPointStatement
import Definitions.hex_e3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDenseClosedPointsChartSplitting
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_f7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfSplitAll
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitAllAndIsSemiAbelian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.FibreSplit

theorem GlobalTheory.ZJ.FibreSplit.exists_splitExt_of_split (K : Type) [Field K] (H : Over (Sp K)) [GrpObj H] [IsCommMonObj H] [Smooth H.hom]
    [IsSeparated H.hom] [QuasiCompact H.hom] (C : Charts H.left) (d : ℕ) (c : Fin d → C.Cl) (h : C.Split c) :
    ∃ E : SplitExt (Sp K), E.IsGt H := by sorry
