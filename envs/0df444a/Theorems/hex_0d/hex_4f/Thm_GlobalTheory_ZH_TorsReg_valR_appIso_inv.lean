-- Prove2me | Theorems.hex_0d.hex_4f.Thm_GlobalTheory_ZH_TorsReg_valR_appIso_inv
-- name    : GlobalTheory.ZH.TorsReg.valR_appIso_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:28:51.641353+00:00
-- url     : https://prove2.me/theorems/0d4fa769-7b4d-5f94-b68e-a7af40a57a4d
-- title:
--   Tors Reg: val R app Iso inv
-- statement:
--   The Tors Reg construction uses the val R app Iso inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaMulRegularAndUnitAlongTorsion.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaMulRegularAndUnitAlongTorsion.lean#L19-L23

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaMulRegularAndUnitAlongTorsion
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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsReg
open GlobalTheory.Points

theorem GlobalTheory.ZH.TorsReg.valR_appIso_inv {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (U : X.Opens) (f : Γ(X, U))
    {C : Type} [CommRing C] (y : Sp C ⟶ X) (hy : ⊤ ≤ y ⁻¹ᵁ U) :
    valR (y ≫ j) (j ''ᵁ U) ((j.appIso U).inv.hom f) = valR y U f := by sorry
