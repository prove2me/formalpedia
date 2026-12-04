-- Prove2me | Theorems.hex_47.hex_7d.Thm_P2M_GlobalTheory_PsiCompare_fam_B_comp_a9537bdcf3ea
-- name    : P2M_GlobalTheory_PsiCompare_fam_B_comp_a9537bdcf3ea
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:42:48.372207+00:00
-- url     : https://prove2.me/theorems/477ded85-f7d3-5c1b-b17d-dbf7bfc9496e
-- title:
--   P2 M Global Theory Psi Compare fam B comp a9537bdcf3ea: P2 M Global Theory Psi Compare fam B comp a9537bdcf3ea
-- statement:
--   The P2 M Global Theory Psi Compare fam B comp a9537bdcf3ea construction uses the P2 M Global Theory Psi Compare fam B comp a9537bdcf3ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationTrivialisationsCorrespond.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationTrivialisationsCorrespond.lean#L125-L135

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PsiCompare
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]

theorem P2M_GlobalTheory_PsiCompare_fam_B_comp_a9537bdcf3ea {D D' : DegPre R} (Φ : D'.P.A ⟶ D.P.A) [IsMonHom Φ] {x : D'.X} {x' : D.X}
    (hc : D'.c x ≫ Φ = D.c x') (κ : Fin 4) : D'.famφB x κ ≫ Φ.left = Φ.left ≫ D.famφB x' κ := by sorry

alias «GlobalTheory».«PsiCompare».«famφB_comp» := P2M_GlobalTheory_PsiCompare_fam_B_comp_a9537bdcf3ea
