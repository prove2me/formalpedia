-- Prove2me | Theorems.hex_3d.hex_50.Thm_UpperTheory_Gal_Desc_desc_of
-- name    : UpperTheory.Gal.Desc.desc_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:09:39.799879+00:00
-- url     : https://prove2.me/theorems/3d507924-a23c-5962-be50-159dc4be8f2d
-- title:
--   Desc: desc of
-- statement:
--   The Desc construction uses the desc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BaseChangeDescent/Strong.lean#L127-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BaseChangeDescent/Strong.lean#L127-L139

import Definitions.hex_24.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_SplitRigidity_SplitRigidAlt
import Definitions.hex_3e.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_BcBackOffTOfSat
import Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_20.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnramifiedAtOfIsSplitAt
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfIsCsd
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_16.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BaseChangeDescent_Strong
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.LFun GlobalTheory.PRep Formalism.UG
open GlobalTheory.GalOfCusp PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange UpperTheory.V.Z.Tf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Desc

theorem UpperTheory.Gal.Desc.desc_of (hB : BcSpeh) (h1 : CompUnique) (h3 : OneFactor) (hJ : GlobalTheory.Published.JacquetShalikaBound)
    (hM : GlobalTheory.Published.CuspidalMultiplicityOne) (hR : SR.SplitRigid) (hT : GOne.Thin) (hU : GOne.UnitOf) (hW : WeakAll) :
    GlobalTheory.Cong.Desc := by sorry
