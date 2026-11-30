-- Prove2me | Theorems.hex_09.hex_8f.Thm_GlobalTheory_UT_PhiProj_phiRel_of_equiv
-- name    : GlobalTheory.UT.PhiProj.phiRel_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:17:41.460025+00:00
-- url     : https://prove2.me/theorems/098f7fde-1df6-58d5-b305-8f88f560fb26
-- title:
--   Phi Proj: phi Rel of equiv
-- statement:
--   The Phi Proj construction uses the phi Rel of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ThetaOperatorsProjectiveRepresentation.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ThetaOperatorsProjectiveRepresentation.lean#L58-L68

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedNormalisation
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenMul
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorsProjectiveRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PhiProj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.UT.PhiProj.phiRel_of_equiv (hG : GlobalFnsSt) {k : ℕ} {p p' : QkPt D F k} (he : QkPt.Equiv D F p p')
    {w : Frm D F k p.g.b} (hw : w.IsGen) : ∃ w' : Frm D F k p'.g.b, w'.IsGen ∧
      ∀ s t, PhiRel D F k p w s t → PhiRel D F k p' w' s t := by sorry
